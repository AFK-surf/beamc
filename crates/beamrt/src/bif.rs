//! Core OTP 29 BIFs (`erlang`, `maps`, `lists`, `records`, `code` subsets) and the
//! arithmetic/comparison kernels behind the `beamrt_bif_*` C-ABI helpers.
//!
//! BIFs never trigger a GC: allocation goes to the young heap or, when it is full, to an
//! overflow fragment (collected at the next safe point). Long-running BIFs (`length/1`,
//! `lists:reverse/2`, `lists:member/2`, `lists:keyfind/3`, `iolist_to_binary/1`, ...)
//! consume reductions in chunks and *trap*: they save their state in `Process::trap`,
//! return [`Exc::trap`], the caller suspends the process for one time slice and calls the
//! BIF again with the same arguments.

use crate::atom;
use crate::bignum::Int;
use crate::binary::BadArg;
use crate::heap::{self, OwnedTerm, TermAlloc};
use crate::keyed::{Keyed, Place};
use crate::map::{self, MapInput};
#[cfg(not(target_arch = "wasm32"))]
use crate::process::Proc;
use crate::process::{Process, Trap};
use crate::record;
use crate::scheduler;
use crate::term::{self, Eterm, Glance};
use crate::{bif_apps, bif_ext, closed_world_bifs, code_reg, exports, net, process_request};
use beamc_core::abi;
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::Mutex;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::OnceLock;

/// Has the calling builtin refuse a call that is not for the caller's scope. This is where a right is
/// asked for, and nothing but the tables ([`right!`], [`by_item!`]) does it.
macro_rules! permitted {
    (any $p:ident) => {};
    (root $p:ident) => {
        if !$p.scope.is_root() {
            return refused();
        }
    };
}

/// Names, and whether each is for the root scope alone.
type Items = &'static [(&'static str, bool)];

/// A builtin that does different things for the name it is given, with a right for each. Which they
/// are is in the table.
macro_rules! by_item {
    (
        $(#[$doc:meta])*
        fn $f:ident($p:ident, $a:ident), $table:ident: $item:expr;
        $( $( $name:literal )|+ => $right:ident $body:expr, )*
        _ => $other:expr $(,)?
    ) => {
        $(#[$doc])*
        fn $f($p: &mut Process, $a: &[Eterm]) -> BifResult {
            let item = $item;
            $(
                if $( item == crate::atom!($name) )||+ {
                    permitted!($right $p);
                    return $body;
                }
            )*
            $other
        }

        const $table: Items = &[$( $( ($name, same_name(stringify!($right), "root")), )+ )*];
    };
}

/// Internal exception class used to request a trap (never visible to Erlang code).
pub const EXC_TRAP: u64 = 0x7F;
pub const EXC_HIBERNATE: u64 = 0x7E;
pub(crate) const EXC_WAIT: u64 = 0x7D;
pub(crate) const EXC_FALLBACK: u64 = 0x7C;
#[cfg(target_arch = "wasm32")]
pub(crate) const EXC_KILL: u64 = 0x7B;
/// Returned only by [`gated_bif`], the stand-in of a builtin a certified image does not admit;
/// [`call_entry`] ends the instance on it, naming the builtin (R-RT-BIF-GATE).
const EXC_GATED: u64 = 0x7A;
/// Not an exception: the call goes on in compiled code ([`Exc::enter`]).
pub(crate) const EXC_ENTER: u64 = 0x79;

const _: () = {
    assert!(EXC_TRAP != EXC_HIBERNATE);
    assert!(EXC_TRAP != EXC_WAIT);
    assert!(EXC_TRAP != EXC_FALLBACK);
    assert!(EXC_HIBERNATE != EXC_WAIT);
    assert!(EXC_HIBERNATE != EXC_FALLBACK);
    assert!(EXC_WAIT != EXC_FALLBACK);
    assert!(EXC_FALLBACK != abi::EXC_NONE);
    assert!(EXC_FALLBACK != abi::EXC_THROW);
    assert!(EXC_FALLBACK != abi::EXC_ERROR);
    assert!(EXC_FALLBACK != abi::EXC_EXIT);
    assert!(EXC_GATED != EXC_TRAP && EXC_GATED != EXC_HIBERNATE && EXC_GATED != EXC_WAIT);
    assert!(EXC_GATED != EXC_FALLBACK && EXC_GATED != 0x7B);
    assert!(EXC_GATED != abi::EXC_NONE && EXC_GATED != abi::EXC_THROW);
    assert!(EXC_GATED != abi::EXC_ERROR && EXC_GATED != abi::EXC_EXIT);
    // Below all of the above and above what Erlang code sees.
    assert!(EXC_ENTER < EXC_GATED && EXC_ENTER > abi::EXC_EXIT);
};

/// A raised exception (`class` is `abi::EXC_*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Exc {
    pub class: u64,
    pub reason: Eterm,
}

impl Exc {
    pub fn error(reason: Eterm) -> Exc {
        Exc {
            class: abi::EXC_ERROR,
            reason,
        }
    }
    pub fn exit(reason: Eterm) -> Exc {
        Exc {
            class: abi::EXC_EXIT,
            reason,
        }
    }
    pub fn throw(reason: Eterm) -> Exc {
        Exc {
            class: abi::EXC_THROW,
            reason,
        }
    }
    pub fn badarg() -> Exc {
        Exc::error(Eterm::BADARG)
    }
    pub fn badarith() -> Exc {
        Exc::error(Eterm::BADARITH)
    }
    pub fn system_limit() -> Exc {
        Exc::error(Eterm::SYSTEM_LIMIT)
    }
    pub fn trap() -> Exc {
        Exc {
            class: EXC_TRAP,
            reason: Eterm::NIL,
        }
    }
    pub fn is_trap(&self) -> bool {
        self.class == EXC_TRAP
    }
    pub(crate) fn hibernate() -> Exc {
        Exc {
            class: EXC_HIBERNATE,
            reason: Eterm::NIL,
        }
    }
    /// Defer execution of a closed-world fast-path override to the compiled Erlang
    /// definition of the same `{M, F, A}`.
    ///
    /// Contract: callers returning `Exc::fallback()` must not allocate on the process
    /// heap / trigger GC and must leave `p.ctx.x_regs[0..arity]` unmodified.
    #[cfg(not(target_os = "wasi"))]
    pub(crate) fn fallback() -> Exc {
        Exc {
            class: EXC_FALLBACK,
            reason: Eterm::NIL,
        }
    }
    /// The call is one of the compiled function at `code`, without arguments. As
    /// [`fallback`](Self::fallback), it is for the builtins of calls that the resolver makes.
    pub(crate) fn enter(code: usize) -> Exc {
        Exc { class: EXC_ENTER, reason: Eterm(code as u64) }
    }
    #[inline]
    pub(crate) fn is_fallback(&self) -> bool {
        self.class == EXC_FALLBACK
    }
    /// `{Tag, Value}` error reason built on the process heap.
    pub fn error2(p: &mut Process, tag: Eterm, v: Eterm) -> Exc {
        Exc::error(heap::make_tuple(p, &[tag, v]))
    }
    pub fn class_atom(&self) -> Eterm {
        match self.class {
            abi::EXC_THROW => Eterm::from_atom(abi::ATOM_THROW),
            abi::EXC_EXIT => Eterm::from_atom(abi::ATOM_EXIT),
            _ => Eterm::ERROR,
        }
    }
}

pub type BifResult = Result<Eterm, Exc>;
pub type BifFn = fn(&mut Process, &[Eterm]) -> BifResult;

/// Reductions charged per BIF call and per chunk of list elements in long BIFs.
pub(crate) const ELEMS_PER_RED: usize = 16;

#[inline]
pub(crate) fn charge(p: &mut Process, reds: i64) {
    p.ctx.reds_left = p.ctx.reds_left.saturating_sub(reds);
}

// ------------------------------------------------------------------------------------------
// Arithmetic kernels
// ------------------------------------------------------------------------------------------

fn num_f64(t: Eterm) -> Option<f64> {
    if t.is_float() {
        Some(t.float_value())
    } else {
        crate::bignum::to_f64(t)
    }
}

fn float_result<A: TermAlloc + ?Sized>(a: &mut A, f: f64) -> BifResult {
    if f.is_finite() {
        Ok(heap::make_float(a, f))
    } else {
        Err(Exc::badarith())
    }
}

fn int_of(t: Eterm) -> Result<Int, Exc> {
    Int::from_term(t).ok_or_else(Exc::badarith)
}

pub fn add<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(i), Some(j)) = (x.as_small(), y.as_small()) {
        return Ok(heap::make_int(a, i + j));
    }
    if x.is_float() || y.is_float() {
        let (Some(f), Some(g)) = (num_f64(x), num_f64(y)) else {
            return Err(Exc::badarith());
        };
        if !x.is_number() || !y.is_number() {
            return Err(Exc::badarith());
        }
        return float_result(a, f + g);
    }
    crate::bignum::add_terms(a, x, y, false)
}

pub fn sub<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(i), Some(j)) = (x.as_small(), y.as_small()) {
        return Ok(heap::make_int(a, i - j));
    }
    if x.is_float() || y.is_float() {
        if !x.is_number() || !y.is_number() {
            return Err(Exc::badarith());
        }
        let (Some(f), Some(g)) = (num_f64(x), num_f64(y)) else {
            return Err(Exc::badarith());
        };
        return float_result(a, f - g);
    }
    crate::bignum::add_terms(a, x, y, true)
}

pub fn mul<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(i), Some(j)) = (x.as_small(), y.as_small()) {
        return Ok(heap::make_int_i128(a, i as i128 * j as i128));
    }
    if x.is_float() || y.is_float() {
        if !x.is_number() || !y.is_number() {
            return Err(Exc::badarith());
        }
        let (Some(f), Some(g)) = (num_f64(x), num_f64(y)) else {
            return Err(Exc::badarith());
        };
        return float_result(a, f * g);
    }
    crate::bignum::mul_terms(a, x, y)
}

/// `/` (always float).
pub fn fdiv<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if !x.is_number() || !y.is_number() {
        return Err(Exc::badarith());
    }
    let (Some(f), Some(g)) = (num_f64(x), num_f64(y)) else {
        return Err(Exc::badarith());
    };
    if g == 0.0 {
        return Err(Exc::badarith());
    }
    float_result(a, f / g)
}

pub fn int_div<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(i), Some(j)) = (x.as_small(), y.as_small()) {
        if j == 0 {
            return Err(Exc::badarith());
        }
        return Ok(heap::make_int(a, i / j));
    }
    crate::bignum::divrem_terms(a, x, y, false)
        .flatten()
        .ok_or_else(Exc::badarith)
}

pub fn rem<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(i), Some(j)) = (x.as_small(), y.as_small()) {
        if j == 0 {
            return Err(Exc::badarith());
        }
        return Ok(Eterm::small(i % j));
    }
    crate::bignum::divrem_terms(a, x, y, true)
        .flatten()
        .ok_or_else(Exc::badarith)
}

pub fn bitop<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm, op: u8) -> BifResult {
    if let (Some(i), Some(j)) = (x.as_small(), y.as_small()) {
        return Ok(Eterm::small(match op {
            b'&' => i & j,
            b'|' => i | j,
            _ => i ^ j,
        }));
    }
    crate::bignum::bitop_terms(a, x, y, op)
}

pub fn bsl<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(xi), Some(n)) = (crate::bignum::term_to_i128(x), y.as_small()) {
        if let Some(res) = crate::bignum::shift_i128_fast(a, xi, n) {
            return Ok(res);
        }
    }
    let v = int_of(x)?;
    match y.as_small() {
        Some(n) => shift_by(a, v, n),
        None => shift_by_bignum(&v, !int_of(y)?.neg),
    }
}

pub fn bsr<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm, y: Eterm) -> BifResult {
    if let (Some(xi), Some(n)) = (crate::bignum::term_to_i128(x), y.as_small()) {
        if let Some(res) = crate::bignum::shift_i128_fast(a, xi, -n) {
            return Ok(res);
        }
    }
    let v = int_of(x)?;
    match y.as_small() {
        // `-n` as an `i64`, never re-encoded as a small: `-(-2^59)` is outside the small
        // range, and `1 bsr -2^59` must be `system_limit`, not a shift by `-2^59`.
        Some(n) => shift_by(a, v, -n),
        None => shift_by_bignum(&v, int_of(y)?.neg),
    }
}

/// `v` shifted left by `n` bits (right for a negative `n`); `system_limit` for a left
/// shift past `BIG_ARITY_MAX` limbs of a non-zero value.
fn shift_by<A: TermAlloc + ?Sized>(a: &mut A, v: Int, n: i64) -> BifResult {
    if n >= 0 {
        if !v.is_zero() && crate::bignum::shift_exceeds_limit(v.mag.len(), n as u64) {
            return Err(Exc::system_limit());
        }
        v.shl(n as u64).to_term_checked(a)
    } else {
        Ok(v.shr(n.unsigned_abs()).to_term(a))
    }
}

/// `v` shifted by a bignum amount, as in ERTS: to the left (`left`) 0 stays 0 and anything
/// else is `system_limit` (`1 bsl (1 bsl 80)`); to the right the result is 0 or -1.
fn shift_by_bignum(v: &Int, left: bool) -> BifResult {
    if !left {
        Ok(Eterm::small(if v.neg { -1 } else { 0 }))
    } else if v.is_zero() {
        Ok(Eterm::small(0))
    } else {
        Err(Exc::system_limit())
    }
}

/// Unary `-`: a float is negated by its sign bit (`-(0.0) =:= -0.0`, as in ERTS), an
/// integer is `0 - x`.
fn neg<A: TermAlloc + ?Sized>(a: &mut A, x: Eterm) -> BifResult {
    if x.is_float() {
        return float_result(a, -x.float_value());
    }
    sub(a, Eterm::small(0), x)
}

// ------------------------------------------------------------------------------------------
// Helpers
// ------------------------------------------------------------------------------------------

fn charlist_to_string(t: Eterm) -> Option<String> {
    let mut s = String::new();
    let mut cur = t;
    while cur.is_cons() {
        let c = cur.head().as_small()?;
        s.push(char::from_u32(u32::try_from(c).ok()?)?);
        cur = cur.tail();
    }
    crate::scope::pass_wide(s.len());
    if cur.is_nil() {
        Some(s)
    } else {
        None
    }
}

/// Text of a charlist, binary (UTF-8) or atom.
pub fn text_of(t: Eterm) -> Option<String> {
    if t.is_atom() {
        return atom::name(t.atom_id()).map(str::to_owned);
    }
    if t.is_binary() {
        return String::from_utf8(crate::binary::to_bytes(t)).ok();
    }
    charlist_to_string(t)
}

pub(crate) fn bool_arg(t: Eterm) -> Result<bool, Exc> {
    if t == Eterm::TRUE {
        Ok(true)
    } else if t == Eterm::FALSE {
        Ok(false)
    } else {
        Err(Exc::badarg())
    }
}

pub(crate) fn as_usize(t: Eterm) -> Result<usize, Exc> {
    t.as_small()
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(Exc::badarg)
}

/// The text of a float that is longer than [`SMALL_INT_TEXT`], or whose bytes do not lie as bytes,
/// read a byte at a time.
struct FloatScan {
    /// How many bytes were read.
    at: usize,
    /// What is left of a list.
    rest: Eterm,
    /// The sign and the digits that count, up to [`FloatScan::DIGITS`] of them.
    text: String,
    digits: usize,
    /// The power of ten that the digits are multiplied by, but for the exponent in the text.
    scale: i64,
    exponent: i64,
    shrinks: bool,
    /// Whether a digit that is not in `text` is none of `0`.
    more: bool,
    /// What was left of a list where the exponent begins.
    before_exponent: Eterm,
    part: FloatPart,
}

#[derive(Clone, Copy, PartialEq)]
enum FloatPart {
    Begin,
    Sign,
    Whole,
    Dot,
    Fraction,
    E,
    ExponentSign,
    Exponent,
}

impl FloatScan {
    /// No two floats next to each other have a middle with more digits (767).
    const DIGITS: usize = 800;
    /// Far beyond what any number of digits makes up for.
    const FAR: i64 = 1 << 56;

    fn new(rest: Eterm) -> Self {
        Self { at: 0, rest, text: String::new(), digits: 0, scale: 0, exponent: 0, shrinks: false, more: false, before_exponent: rest, part: FloatPart::Begin }
    }

    /// Reads one more byte; `None` if no float goes on with it.
    fn step(&mut self, byte: u8) -> Option<()> {
        use FloatPart::*;
        self.part = match (self.part, byte) {
            (Begin, b'+') => Sign,
            (Begin, b'-') => {
                self.text.push('-');
                Sign
            }
            (Begin | Sign | Whole, b'0'..=b'9') => Whole,
            (Whole, b'.') => Dot,
            (Dot | Fraction, b'0'..=b'9') => Fraction,
            (Fraction, b'e' | b'E') => E,
            (E, b'+') => ExponentSign,
            (E, b'-') => {
                self.shrinks = true;
                ExponentSign
            }
            (E | ExponentSign | Exponent, b'0'..=b'9') => {
                self.exponent = (10 * self.exponent + i64::from(byte - b'0')).min(Self::FAR);
                Exponent
            }
            _ => return None,
        };
        if matches!(self.part, Whole | Fraction) && byte.is_ascii_digit() {
            let kept = self.digits < Self::DIGITS;
            if kept && (self.digits != 0 || byte != b'0') {
                self.text.push(char::from(byte));
                self.digits += 1;
            }
            self.more |= !kept && byte != b'0';
            self.scale += i64::from(!kept) - i64::from(self.part == Fraction);
        }
        Some(())
    }

    fn finish(mut self) -> Option<f64> {
        if !matches!(self.part, FloatPart::Fraction | FloatPart::Exponent) {
            return None;
        }
        if self.digits == 0 {
            self.text.push('0');
        }
        if self.more {
            // More than nothing beyond the last digit is as good as any more.
            self.text.push('1');
            self.scale -= 1;
        }
        let exponent = if self.shrinks { -self.exponent } else { self.exponent };
        let text = format!("{}e{}", self.text, self.scale + exponent);
        text.parse::<f64>().ok().filter(|f| f.is_finite())
    }
}

/// [`parse_float_text`] of all that `next` gives, in turns: `Ok(None)` is the end.
fn parse_long_float(
    p: &mut Process,
    term: Eterm,
    next: fn(&mut FloatScan) -> Result<Option<u8>, Exc>,
) -> BifResult {
    let mut scan = take_trap::<FloatScan>(p, BIF_FLOAT_PARSE).map_or_else(|| FloatScan::new(term), |scan| *scan);
    let mut steps = 0;
    while let Some(byte) = next(&mut scan)? {
        scan.step(byte).ok_or_else(Exc::badarg)?;
        scan.at += 1;
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_FLOAT_PARSE, scan));
        }
    }
    let f = scan.finish().ok_or_else(Exc::badarg)?;
    Ok(heap::make_float(p, f))
}

/// The float that the list `text` begins with, which may have a `,` for the dot, and the rest of it.
pub(crate) fn float_prefix(p: &mut Process, text: Eterm) -> Result<Option<(f64, Eterm)>, Exc> {
    if p.trap.is_none() {
        if let Some(short) = short_float_prefix(text) {
            return Ok(short);
        }
    }
    long_float_prefix(p, text)
}

/// [`float_prefix`] of a text of any length, in turns.
fn long_float_prefix(p: &mut Process, text: Eterm) -> Result<Option<(f64, Eterm)>, Exc> {
    let mut scan = take_trap::<FloatScan>(p, BIF_FLOAT_PARSE).map_or_else(|| FloatScan::new(text), |scan| *scan);
    let mut steps = 0;
    while let Some(byte) = list_byte(scan.rest) {
        let before = scan.rest;
        if scan.step(if byte == b',' { b'.' } else { byte }).is_none() {
            break;
        }
        if scan.part == FloatPart::E {
            scan.before_exponent = before;
        }
        scan.rest = before.tail();
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_FLOAT_PARSE, scan));
        }
    }
    if matches!(scan.part, FloatPart::E | FloatPart::ExponentSign) {
        // No exponent without a digit.
        (scan.part, scan.shrinks, scan.rest) = (FloatPart::Fraction, false, scan.before_exponent);
    }
    let rest = scan.rest;
    Ok(scan.finish().map(|value| (value, rest)))
}

/// [`float_prefix`] of a text that ends, or goes on with something else, within [`SMALL_INT_TEXT`] bytes: no
/// more are read, whatever comes. It is the grammar of [`FloatScan`] once more, for speed:
/// `a_float_prefix_is_the_same_both_ways` holds the two together.
fn short_float_prefix(mut list: Eterm) -> Option<Option<(f64, Eterm)>> {
    let mut text = [0; SMALL_INT_TEXT];
    let mut len = 0;
    // The first bytes of `list` that `is` holds for are moved to `text`: their number, unless there is no room for one.
    let mut take = |list: &mut Eterm, most: usize, is: fn(u8) -> bool| {
        let from = len;
        while len - from < most {
            let Some(byte) = list_byte(*list).filter(|&byte| is(byte)) else { break };
            *text.get_mut(len)? = if byte == b',' { b'.' } else { byte };
            len += 1;
            *list = list.tail();
        }
        Some(len - from)
    };
    let (sign, digit) = (|byte: u8| matches!(byte, b'+' | b'-'), |byte: u8| byte.is_ascii_digit());
    take(&mut list, 1, sign)?;
    if take(&mut list, usize::MAX, digit)? == 0
        || take(&mut list, 1, |byte| matches!(byte, b'.' | b','))? == 0
        || take(&mut list, usize::MAX, digit)? == 0
    {
        return Some(None);
    }
    let (mut rest, mut end) = (list, 0);
    if take(&mut rest, 1, |byte| matches!(byte, b'e' | b'E'))? != 0 {
        end = 1 + take(&mut rest, 1, sign)?;
        if take(&mut rest, usize::MAX, digit)? != 0 {
            (list, end) = (rest, 0);
        }
    }
    let value = std::str::from_utf8(&text[..len - end]).ok()?.parse::<f64>().ok()?;
    Some(value.is_finite().then_some((value, list)))
}

fn next_of_list(scan: &mut FloatScan) -> Result<Option<u8>, Exc> {
    if scan.rest.is_nil() {
        return Ok(None);
    }
    let byte = list_byte(scan.rest).ok_or_else(Exc::badarg)?;
    scan.rest = scan.rest.tail();
    Ok(Some(byte))
}

fn next_of_binary(scan: &mut FloatScan) -> Result<Option<u8>, Exc> {
    Ok(crate::binary::read_byte_at(scan.rest, scan.at))
}

/// The byte a list begins with.
fn list_byte(list: Eterm) -> Option<u8> {
    if !list.is_cons() {
        return None;
    }
    u8::try_from(list.head().as_small()?).ok()
}

fn parse_float_text(s: &str) -> Option<f64> {
    // Erlang requires digits on both sides of the dot.
    let b = s.as_bytes();
    let dot = s.find('.')?;
    if dot == 0
        || !b[dot - 1].is_ascii_digit()
        || dot + 1 >= b.len()
        || !b[dot + 1].is_ascii_digit()
    {
        return None;
    }
    s.parse::<f64>().ok().filter(|f| f.is_finite())
}

// ------------------------------------------------------------------------------------------
// BIF implementations
// ------------------------------------------------------------------------------------------

macro_rules! arith2 {
    ($name:ident, $f:expr) => {
        fn $name(p: &mut Process, a: &[Eterm]) -> BifResult {
            charge(p, 1);
            $f(p, a[0], a[1])
        }
    };
}
arith2!(b_add, add);
arith2!(b_sub, sub);
fn b_mul(p: &mut Process, a: &[Eterm]) -> BifResult {
    charge(p, 1);
    crate::bignum::arithmetic(p, a[0], a[1], crate::bignum::Operation::Mul)
}
arith2!(b_fdiv, fdiv);
fn b_div(p: &mut Process, a: &[Eterm]) -> BifResult {
    charge(p, 1);
    crate::bignum::arithmetic(p, a[0], a[1], crate::bignum::Operation::Div)
}
fn b_rem(p: &mut Process, a: &[Eterm]) -> BifResult {
    charge(p, 1);
    crate::bignum::arithmetic(p, a[0], a[1], crate::bignum::Operation::Rem)
}
fn b_bsl(p: &mut Process, a: &[Eterm]) -> BifResult {
    charge(p, 1);
    crate::bignum::arithmetic(p, a[0], a[1], crate::bignum::Operation::ShiftLeft)
}
fn b_bsr(p: &mut Process, a: &[Eterm]) -> BifResult {
    charge(p, 1);
    crate::bignum::arithmetic(p, a[0], a[1], crate::bignum::Operation::ShiftRight)
}
fn b_band(p: &mut Process, a: &[Eterm]) -> BifResult {
    bitop(p, a[0], a[1], b'&')
}
fn b_bor(p: &mut Process, a: &[Eterm]) -> BifResult {
    bitop(p, a[0], a[1], b'|')
}
fn b_bxor(p: &mut Process, a: &[Eterm]) -> BifResult {
    bitop(p, a[0], a[1], b'^')
}
fn b_bnot(p: &mut Process, a: &[Eterm]) -> BifResult {
    if let Some(i) = a[0].as_small() {
        return Ok(Eterm::small(!i));
    }
    crate::bignum::bnot_term(p, a[0])
}
fn b_neg(p: &mut Process, a: &[Eterm]) -> BifResult {
    neg(p, a[0])
}
fn b_plus1(_: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0].is_number() {
        Ok(a[0])
    } else {
        Err(Exc::badarith())
    }
}
fn b_abs(p: &mut Process, a: &[Eterm]) -> BifResult {
    let x = a[0];
    if x.is_float() {
        return float_result(p, x.float_value().abs());
    }
    let i = Int::from_term(x).ok_or_else(Exc::badarg)?;
    Ok(if i.neg { i.negated().to_term(p) } else { x })
}
fn b_float(p: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0].is_float() {
        return Ok(a[0]);
    }
    let f = crate::bignum::to_f64(a[0]).ok_or_else(Exc::badarg)?;
    if !a[0].is_integer() {
        return Err(Exc::badarg());
    }
    Ok(heap::make_float(p, f))
}
fn rounding(p: &mut Process, x: Eterm, f: fn(f64) -> f64) -> BifResult {
    if x.is_integer() {
        return Ok(x);
    }
    if !x.is_float() {
        return Err(Exc::badarg());
    }
    let r = f(x.float_value());
    // Integral floats in the small range (|r| < 2^59, exactly representable as i64): no
    // bignum detour (fasta truncates one float per output character).
    if r.abs() < (1u64 << 59) as f64 {
        return Ok(Eterm::small(r as i64));
    }
    Ok(Int::from_f64_trunc(r).to_term(p))
}
fn b_trunc(p: &mut Process, a: &[Eterm]) -> BifResult {
    rounding(p, a[0], f64::trunc)
}
fn b_round(p: &mut Process, a: &[Eterm]) -> BifResult {
    rounding(p, a[0], f64::round)
}
fn b_ceil(p: &mut Process, a: &[Eterm]) -> BifResult {
    rounding(p, a[0], f64::ceil)
}
fn b_floor(p: &mut Process, a: &[Eterm]) -> BifResult {
    rounding(p, a[0], f64::floor)
}
/// The order of two terms, or the call goes on in the next turn.
#[inline(always)]
fn compare(p: &mut Process, a: Eterm, b: Eterm) -> Result<std::cmp::Ordering, Exc> {
    p.compare(a, b, false).ok_or_else(Exc::trap)
}

fn b_max(p: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(if compare(p, a[0], a[1])?.is_lt() {
        a[1]
    } else {
        a[0]
    })
}
fn b_min(p: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(if compare(p, a[1], a[0])?.is_lt() {
        a[1]
    } else {
        a[0]
    })
}

macro_rules! cmp_bif {
    ($name:ident, |$p:ident, $x:ident, $y:ident| $e:expr) => {
        fn $name($p: &mut Process, a: &[Eterm]) -> BifResult {
            let ($x, $y) = (a[0], a[1]);
            Ok(Eterm::from_bool($e))
        }
    };
}
cmp_bif!(b_eq, |p, x, y| p.equal(x, y, false).ok_or_else(Exc::trap)?);
cmp_bif!(b_ne, |p, x, y| !p.equal(x, y, false).ok_or_else(Exc::trap)?);
cmp_bif!(b_eqx, |p, x, y| p.equal(x, y, true).ok_or_else(Exc::trap)?);
cmp_bif!(b_nex, |p, x, y| !p.equal(x, y, true).ok_or_else(Exc::trap)?);
cmp_bif!(b_lt, |p, x, y| compare(p, x, y)?.is_lt());
cmp_bif!(b_gt, |p, x, y| compare(p, x, y)?.is_gt());
cmp_bif!(b_le, |p, x, y| compare(p, x, y)?.is_le());
cmp_bif!(b_ge, |p, x, y| compare(p, x, y)?.is_ge());

fn b_not(_: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(!bool_arg(a[0])?))
}
fn b_and(_: &mut Process, a: &[Eterm]) -> BifResult {
    let (x, y) = (bool_arg(a[0])?, bool_arg(a[1])?);
    Ok(Eterm::from_bool(x && y))
}
fn b_or(_: &mut Process, a: &[Eterm]) -> BifResult {
    let (x, y) = (bool_arg(a[0])?, bool_arg(a[1])?);
    Ok(Eterm::from_bool(x || y))
}
fn b_xor(_: &mut Process, a: &[Eterm]) -> BifResult {
    let (x, y) = (bool_arg(a[0])?, bool_arg(a[1])?);
    Ok(Eterm::from_bool(x ^ y))
}

macro_rules! type_test {
    ($name:ident, $m:ident) => {
        fn $name(_: &mut Process, a: &[Eterm]) -> BifResult {
            Ok(Eterm::from_bool(a[0].$m()))
        }
    };
}
type_test!(b_is_atom, is_atom);
fn b_is_binary(_: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(a[0].is_binary() && !a[0].is_match_ctx()))
}
fn b_is_bitstring(_: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(a[0].is_bitstring() && !a[0].is_match_ctx()))
}
type_test!(b_is_boolean, is_boolean);
type_test!(b_is_float, is_float);
type_test!(b_is_function, is_fun);
type_test!(b_is_integer, is_integer);
type_test!(b_is_list, is_list);
type_test!(b_is_map, is_map);
type_test!(b_is_number, is_number);
type_test!(b_is_pid, is_pid);
type_test!(b_is_port, is_port);
type_test!(b_is_reference, is_ref);
type_test!(b_is_tuple, is_tuple);
type_test!(b_is_record1, is_record);

fn fun_arity(f: Eterm) -> Option<u32> {
    if !f.is_fun() {
        return None;
    }
    if f.subtag() == abi::HDR_EXPORT {
        Some(f.word_term(2).small_value() as u32)
    } else {
        Some(unsafe { (*(f.word(0) as *const term::FunEntry)).arity })
    }
}
/// Whether `f` is a fun of arity `n`.
pub(crate) fn has_arity(f: Eterm, n: Eterm) -> bool {
    n.as_small().is_some_and(|n| fun_arity(f).map(i64::from) == Some(n))
}
fn b_is_function2(_: &mut Process, a: &[Eterm]) -> BifResult {
    // Any non-negative arity is one a fun could have; a bignum is just never equal.
    let n = a[1];
    if !(n.as_small().is_some_and(|n| n >= 0) || n.is_boxed() && n.subtag() == abi::HDR_BIGNUM_POS) {
        return Err(Exc::badarg());
    }
    Ok(Eterm::from_bool(has_arity(a[0], a[1])))
}
fn b_is_record2(_: &mut Process, a: &[Eterm]) -> BifResult {
    let r = a[0];
    if !a[1].is_atom() {
        return Err(Exc::badarg());
    }
    if r.is_record() {
        return Ok(Eterm::from_bool(record::name(r) == a[1]));
    }
    // Classic tuple records.
    Ok(Eterm::from_bool(
        r.is_tuple() && !r.tuple_elems().is_empty() && r.tuple_elems()[0] == a[1],
    ))
}
/// `is_record(Term, Tag, Size)` for a tuple, `is_record(Term, Module, Name)` for a native record;
/// `None` for arguments that can be neither.
pub(crate) fn is_record3(r: Eterm, tag: Eterm, size: Eterm) -> Option<bool> {
    if !tag.is_atom() || !(size.is_atom() || size.is_small()) {
        return None;
    }
    if r.is_record() {
        return Some(record::module(r) == tag && record::name(r) == size);
    }
    let elems = if r.is_tuple() { r.tuple_elems() } else { &[] };
    Some(elems.first() == Some(&tag) && size.as_small() == Some(elems.len() as i64))
}
fn b_is_record3(_: &mut Process, a: &[Eterm]) -> BifResult {
    is_record3(a[0], a[1], a[2]).map(Eterm::from_bool).ok_or_else(Exc::badarg)
}

// ---- tuples ----
fn b_element(_: &mut Process, a: &[Eterm]) -> BifResult {
    let i = as_usize(a[0])?;
    if !a[1].is_tuple() {
        return Err(Exc::badarg());
    }
    let e = a[1].tuple_elems();
    if i == 0 || i > e.len() {
        return Err(Exc::badarg());
    }
    Ok(e[i - 1])
}

/// A copy of a tuple with something else at one place. Whoever makes one that is no wider than
/// [`crate::scope::WIDE`] does so at once.
pub(crate) struct Splice<'a> {
    pub from: &'a [Eterm],
    /// The place, from 0 on.
    pub at: usize,
    /// How many elements are left out there.
    pub skip: usize,
    /// What is put there.
    pub new: Option<Eterm>,
}

impl Splice<'_> {
    pub fn arity(&self) -> usize {
        self.from.len() - self.skip + usize::from(self.new.is_some())
    }

    /// Goes on with `tuple` by about `most` elements.
    fn step(&self, tuple: &mut heap::TupleBuilder, most: usize) {
        let filled = tuple.filled();
        let (start, end) = if filled < self.at {
            (filled, self.at)
        } else {
            let new = usize::from(self.new.is_some());
            if let Some(new) = self.new.filter(|_| filled == self.at) {
                tuple.push(new);
            }
            (tuple.filled() - new + self.skip, self.from.len())
        };
        tuple.extend(&self.from[start..end.min(start.saturating_add(most))]);
    }

    pub fn copy(self, p: &mut Process) -> BifResult {
        let arity = self.arity();
        if arity > crate::scope::WIDE {
            return self.copy_wide(p, arity);
        }
        let mut tuple = heap::TupleBuilder::new(p, arity);
        while tuple.remaining() != 0 {
            self.step(&mut tuple, arity);
        }
        Ok(tuple.finish())
    }

    /// The same, giving up the turn whenever it is over.
    #[cold]
    #[inline(never)]
    fn copy_wide(self, p: &mut Process, arity: usize) -> BifResult {
        let mut tuple = if let Some(tuple) = take_trap::<heap::TupleBuilder>(p, BIF_SPLICE_TUPLE) {
            *tuple
        } else {
            if !crate::scope::has_room(8 * arity) {
                return Err(Exc::system_limit());
            }
            heap::TupleBuilder::new(p, arity)
        };
        loop {
            let filled = tuple.filled();
            self.step(&mut tuple, (p.ctx.reds_left.max(1) as usize).saturating_mul(ELEMS_PER_RED));
            charge(p, (tuple.filled() - filled).div_ceil(ELEMS_PER_RED) as i64);
            if tuple.remaining() == 0 {
                return Ok(tuple.finish());
            }
            if p.ctx.reds_left <= 0 {
                return Err(set_trap(p, BIF_SPLICE_TUPLE, tuple));
            }
        }
    }
}

fn b_setelement(p: &mut Process, a: &[Eterm]) -> BifResult {
    let i = as_usize(a[0])?;
    if !a[1].is_tuple() {
        return Err(Exc::badarg());
    }
    let from = a[1].tuple_elems();
    if i == 0 || i > from.len() {
        return Err(Exc::badarg());
    }
    if from.len() > crate::scope::WIDE {
        return Splice { from, at: i - 1, skip: 1, new: Some(a[2]) }.copy_wide(p, from.len());
    }
    Ok(heap::copy_tuple_with(p, a[1], Some((i - 1, a[2])), None))
}
fn b_tuple_size(_: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_tuple() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::small(a[0].tuple_elems().len() as i64))
}
/// `size/1`: a tuple's arity, or a bitstring's whole bytes. Unlike `byte_size/1`, a partial
/// last byte does not count (`size(<<0:17>>)` is 2): OTP's `size_1` returns
/// `BYTE_SIZE(bitstring_size(..))`, the bit size divided by 8 (`erl_bif_guard.c:317-335`).
fn b_size(p: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0].is_tuple() {
        return b_tuple_size(p, a);
    }
    if !a[0].is_bitstring() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::small((crate::binary::bit_size(a[0]) / 8) as i64))
}
struct TupleListState {
    end: usize,
    list: Eterm,
}

fn b_tuple_to_list(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_tuple() {
        return Err(Exc::badarg());
    }
    list_of(p, a[0].tuple_elems())
}

/// The list of so many words of a term that the caller has as its argument.
fn list_of(p: &mut Process, elems: &[Eterm]) -> BifResult {
    let mut state = take_trap::<TupleListState>(p, BIF_TUPLE_TO_LIST)
        .map(|state| *state)
        .unwrap_or(TupleListState {
            end: elems.len(),
            list: Eterm::NIL,
        });
    while state.end >= ELEMS_PER_RED {
        let start = state.end - ELEMS_PER_RED;
        state.list = heap::make_list_with_tail(p, &elems[start..state.end], state.list);
        state.end = start;
        charge(p, 1);
        if p.ctx.reds_left <= 0 && state.end != 0 {
            return Err(set_trap(p, BIF_TUPLE_TO_LIST, state));
        }
    }
    Ok(heap::make_list_with_tail(
        p,
        &elems[..state.end],
        state.list,
    ))
}

/// OTP `MAX_ARITYVAL` (`(1 << 24) - 1 = 16_777_215`): maximum tuple arity.
pub(crate) const MAX_TUPLE_ARITY: usize = (1 << 24) - 1;

struct ListTupleState {
    list: Eterm,
    count: usize,
    tuple: Option<heap::TupleBuilder>,
}

fn b_list_to_tuple(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut state = take_trap::<ListTupleState>(p, BIF_LIST_TO_TUPLE)
        .map(|state| *state)
        .unwrap_or(ListTupleState {
            list: a[0],
            count: 0,
            tuple: None,
        });
    let mut steps = 0;
    if state.tuple.is_none() {
        while state.list.is_cons() {
            state.count += 1;
            if state.count > MAX_TUPLE_ARITY {
                return Err(Exc::badarg());
            }
            state.list = state.list.tail();
            if budget_chunk(p, &mut steps) {
                return Err(set_trap(p, BIF_LIST_TO_TUPLE, state));
            }
        }
        if !state.list.is_nil() {
            return Err(Exc::badarg());
        }
        state.tuple = Some(heap::TupleBuilder::new(p, state.count));
        state.list = a[0];
    }
    let mut tuple = state.tuple.take().expect("list arity is known");
    while state.list.is_cons() {
        tuple.push(state.list.head());
        state.list = state.list.tail();
        if budget_chunk(p, &mut steps) && state.list.is_cons() {
            state.tuple = Some(tuple);
            return Err(set_trap(p, BIF_LIST_TO_TUPLE, state));
        }
    }
    Ok(tuple.finish())
}

struct MakeTupleState {
    tuple: heap::TupleBuilder,
    init: Eterm,
}

fn b_make_tuple(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut state = if let Some(state) = take_trap::<MakeTupleState>(p, BIF_MAKE_TUPLE) {
        *state
    } else {
        let n = as_usize(a[0])?;
        if n > MAX_TUPLE_ARITY {
            return Err(Exc::badarg());
        }
        if n > crate::scope::WIDE && !crate::scope::has_room(8 * n) {
            return Err(Exc::system_limit());
        }
        MakeTupleState {
            tuple: heap::TupleBuilder::new(p, n),
            init: a.get(2).copied().unwrap_or(Eterm::NIL),
        }
    };
    let mut steps = 0;
    while state.tuple.remaining() != 0 {
        state.tuple.push(a[1]);
        if budget_chunk(p, &mut steps) && (state.tuple.remaining() != 0 || state.init.is_cons()) {
            return Err(set_trap(p, BIF_MAKE_TUPLE, state));
        }
    }
    while state.init.is_cons() {
        let pair = state.init.head();
        if !pair.is_tuple() {
            return Err(Exc::badarg());
        }
        let [index, value] = pair.tuple_elems() else {
            return Err(Exc::badarg());
        };
        let index = as_usize(*index)?.checked_sub(1).ok_or_else(Exc::badarg)?;
        if !state.tuple.replace(index, *value) {
            return Err(Exc::badarg());
        }
        state.init = state.init.tail();
        if budget_chunk(p, &mut steps) && state.init.is_cons() {
            return Err(set_trap(p, BIF_MAKE_TUPLE, state));
        }
    }
    if !state.init.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(state.tuple.finish())
}
fn b_append_element(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_tuple() {
        return Err(Exc::badarg());
    }
    let from = a[0].tuple_elems();
    if from.len() >= crate::scope::WIDE {
        if from.len() >= MAX_TUPLE_ARITY {
            return Err(Exc::badarg());
        }
        return Splice { from, at: from.len(), skip: 0, new: Some(a[1]) }.copy_wide(p, from.len() + 1);
    }
    Ok(heap::copy_tuple_with(p, a[0], None, Some(a[1])))
}

// ---- lists (preemptible) ----
struct LenState {
    cur: Eterm,
    n: usize,
}

const BIF_LENGTH: usize = 0;
const BIF_REVERSE: usize = 1;
const BIF_MEMBER: usize = 2;
const BIF_KEYFIND: usize = 3;
const BIF_IOLIST: usize = 4;
pub(crate) const BIF_PROCESS_INFO: usize = 5;
pub(crate) const BIF_GARBAGE_COLLECT: usize = 6;
const BIF_SUSPEND_PROCESS: usize = 7;
pub(crate) const BIF_IS_PROCESS_ALIVE: usize = 8;
const BIF_APPEND: usize = 9;
const BIF_SUBTRACT: usize = 10;
const BIF_TUPLE_TO_LIST: usize = 11;
const BIF_LIST_TO_TUPLE: usize = 12;
const BIF_MAKE_TUPLE: usize = 13;
const BIF_BINARY_TO_LIST: usize = 14;
pub(crate) const BIF_CHECKSUM: usize = 15;
pub(crate) const BIF_ETS_DRAIN: usize = 16;
pub(crate) const BIF_ETS_SCAN: usize = 17;
const BIF_MAP_LIST: usize = 18;
const BIF_MAP_BUILD: usize = 19;
pub(crate) const BIF_ETF_ENCODE: usize = 20;
pub(crate) const BIF_ETF_DECODE: usize = 21;
pub(crate) const BIF_UNICODE: usize = 22;
pub(crate) const BIF_BINARY_SEARCH: usize = 23;
pub(crate) const BIF_CRYPTO_DIGEST: usize = 24;
pub(crate) const BIF_CRYPTO_MAC: usize = 25;
pub(crate) const BIF_CRYPTO_EQUALS: usize = 26;
#[cfg(target_arch = "wasm32")]
pub(crate) const BIF_CRYPTO_RAND: usize = 27;
pub(crate) const BIF_BINARY_COPY: usize = 28;
pub(crate) const BIF_IOLIST_SIZE: usize = 29;
pub(crate) const BIF_BITLIST: usize = 30;
pub(crate) const BIF_COMMON_AFFIX: usize = 31;
/// A port BIF waiting on an op a busy reactor host port queued (`port.rs` `HostQueue`).
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub(crate) const BIF_HOST_PORT_WAIT: usize = 32;
// Continuation ids are one namespace: a continuation is taken only by the id that saved it,
// and one id names one state type (`Process::take_trap_state`).
pub(crate) const BIF_HASH: usize = 33;
pub(crate) const BIF_BIGNUM_ARITHMETIC: usize = 34;
pub(crate) const BIF_BIGNUM_TO_LIST: usize = 35;
pub(crate) const BIF_BIGNUM_PARSE: usize = 36;
pub(crate) const BIF_RE_RUN: usize = 37;
pub(crate) const BIF_RE_REPLACE: usize = 38;
pub(crate) const BIF_RE_SPLIT: usize = 39;
pub(crate) const BIF_RE_COMPILE: usize = 42;
pub(crate) const BIF_SYSTEM_CHECK: usize = 43;
pub(crate) const BIF_WALL_TIME: usize = 44;
pub(crate) const BIF_GROUP_LEADER: usize = 45;
pub(crate) const BIF_CRYPTO_EXOR: usize = 46;
pub(crate) const BIF_CRYPTO_MLDSA: usize = 47;
pub(crate) const BIF_MATCH_SPEC_RUN: usize = 49;
pub(crate) const BIF_CONVERT_TIME_UNIT: usize = 50;
const BIF_SPLICE_TUPLE: usize = 51;
const BIF_FLOAT_PARSE: usize = 52;
// Those of a [`Fold`] each.
const BIF_OPTION_NAMES: usize = 53;
const BIF_FLUSH: usize = 54;
pub(crate) const BIF_FLOAT_OPTIONS: usize = 55;
pub(crate) const BIF_SEARCH_OPTIONS: usize = 56;
pub(crate) const BIF_PATTERNS: usize = 57;
pub(crate) const BIF_ENCODE_OPTIONS: usize = 58;
pub(crate) const BIF_MONITOR_OPTIONS: usize = 59;
pub(crate) const BIF_SPAWN_OPTIONS: usize = 60;
pub(crate) const BIF_COLLECT_OPTIONS: usize = 61;
const BIF_RECORD_FIELDS: usize = 62;
const BIF_ERROR_INFO: usize = 66;
pub(crate) const BIF_TABLE_OPTIONS: usize = 67;
const BIF_ALIAS_OPTIONS: usize = 68;

const BIF_RECORD_COPY: usize = 63;
pub(crate) const BIF_BIGNUM_PARSE_BINARY: usize = 64;
pub(crate) const BIF_LEADING_ZEROS: usize = 65;
pub(crate) const BIF_INFO_ITEMS: usize = 69;
pub(crate) const BIF_INFO_ANSWER: usize = 70;
pub(crate) const BIF_IS_7BIT: usize = 71;
pub(crate) const BIF_SEND_COPY: usize = 72;
pub(crate) const BIF_SPAWN_COPY: usize = 73;
pub(crate) const BIF_ETS_INSERT: usize = 74;
pub(crate) const BIF_ETS_UPDATE: usize = 75;
pub(crate) const BIF_MAP_LINKS: usize = 76;
pub(crate) const BIF_LARGE_TERMS: usize = 77;
pub(crate) const BIF_MAP_KEYS: usize = 78;
/// The process collects its own large heap. Nothing is kept, so there is nothing to scan.
pub(crate) const BIF_COLLECTED: usize = 79;
pub(crate) const BIF_RECORD_UPDATE: usize = 80;
const BIF_ENTRIES: usize = 81;
const BIF_KEYS: usize = 82;
const BIF_ROOM: usize = 83;

/// Every continuation id; `continuation_ids_are_distinct` checks that no two are equal.
#[cfg(test)]
const CONTINUATION_IDS: &[usize] = &[
    BIF_LENGTH, BIF_REVERSE, BIF_MEMBER, BIF_KEYFIND, BIF_IOLIST, BIF_PROCESS_INFO,
    BIF_GARBAGE_COLLECT, BIF_SUSPEND_PROCESS, BIF_IS_PROCESS_ALIVE, BIF_APPEND, BIF_SUBTRACT,
    BIF_TUPLE_TO_LIST, BIF_LIST_TO_TUPLE, BIF_MAKE_TUPLE, BIF_BINARY_TO_LIST, BIF_CHECKSUM,
    BIF_ETS_DRAIN, BIF_ETS_SCAN, BIF_MAP_LIST, BIF_MAP_BUILD, BIF_ETF_ENCODE, BIF_ETF_DECODE,
    BIF_UNICODE, BIF_BINARY_SEARCH, BIF_CRYPTO_DIGEST, BIF_CRYPTO_MAC, BIF_CRYPTO_EQUALS,
    27, // BIF_CRYPTO_RAND (wasm32 only)
    BIF_BINARY_COPY, BIF_IOLIST_SIZE, BIF_BITLIST, BIF_COMMON_AFFIX,
    32, // BIF_HOST_PORT_WAIT (bare Wasm only)
    BIF_HASH, BIF_BIGNUM_ARITHMETIC, BIF_BIGNUM_TO_LIST, BIF_BIGNUM_PARSE, BIF_RE_RUN,
    BIF_RE_REPLACE, BIF_RE_SPLIT, BIF_RE_COMPILE, BIF_SYSTEM_CHECK,
    BIF_WALL_TIME, BIF_GROUP_LEADER, BIF_CRYPTO_EXOR, BIF_CRYPTO_MLDSA,
    BIF_MATCH_SPEC_RUN, BIF_CONVERT_TIME_UNIT, BIF_SPLICE_TUPLE,
    BIF_FLOAT_PARSE, BIF_OPTION_NAMES, BIF_FLUSH, BIF_FLOAT_OPTIONS, BIF_SEARCH_OPTIONS,
    BIF_PATTERNS, BIF_ENCODE_OPTIONS, BIF_MONITOR_OPTIONS, BIF_SPAWN_OPTIONS, BIF_COLLECT_OPTIONS,
    BIF_RECORD_FIELDS, BIF_RECORD_COPY, BIF_BIGNUM_PARSE_BINARY, BIF_LEADING_ZEROS,
    BIF_ERROR_INFO, BIF_TABLE_OPTIONS, BIF_ALIAS_OPTIONS, BIF_INFO_ITEMS, BIF_INFO_ANSWER,
    BIF_IS_7BIT, BIF_SEND_COPY, BIF_SPAWN_COPY, BIF_ETS_INSERT, BIF_ETS_UPDATE, BIF_MAP_LINKS, BIF_LARGE_TERMS, BIF_MAP_KEYS, BIF_COLLECTED,
    BIF_RECORD_UPDATE,
    BIF_ENTRIES, BIF_KEYS, BIF_ROOM,
];

struct SuspendTrap {
    ref_id: u64,
}

fn b_suspend_process1(p: &mut Process, a: &[Eterm]) -> BifResult {
    let ref_id = if let Some(state) = take_trap::<SuspendTrap>(p, BIF_SUSPEND_PROCESS) {
        state.ref_id
    } else {
        let res = crate::process_request::suspend_process(p, &[a[0], Eterm::NIL])?;
        if res == Eterm::TRUE || res == Eterm::FALSE {
            return Ok(res);
        }
        if res == Eterm::SYSTEM_LIMIT {
            return Err(Exc::system_limit());
        }
        if !res.is_local_ref() {
            return Err(Exc::badarg());
        }
        res.word(0)
    };
    scheduler::fetch_signals(p);
    p.mbox.reset();
    let mut found = None;
    while let Some(msg) = p.mbox.peek() {
        if msg.is_tuple() {
            if let &[tag, val] = msg.tuple_elems() {
                if tag.is_local_ref() && tag.word(0) == ref_id {
                    let _ = p.mbox.remove();
                    found = Some(val);
                    break;
                }
            }
        }
        p.mbox.advance();
    }
    p.mbox.reset();
    if let Some(val) = found {
        if val == Eterm::TRUE || val == Eterm::FALSE {
            return Ok(val);
        }
        if val == Eterm::SYSTEM_LIMIT {
            return Err(Exc::system_limit());
        }
        return Err(Exc::badarg());
    }
    let mut trap = set_trap(p, BIF_SUSPEND_PROCESS, SuspendTrap { ref_id });
    trap.class = EXC_WAIT;
    Err(trap)
}

pub(crate) fn take_trap<T: 'static>(p: &mut Process, id: usize) -> Option<Box<T>> {
    p.take_trap_state(id)
}

pub(crate) fn set_trap<T: std::any::Any + Send>(p: &mut Process, id: usize, st: T) -> Exc {
    p.put_trap(Trap {
        bif: id,
        state: Box::new(st),
        within: None,
    });
    Exc::trap()
}

/// Walks up to the reduction budget; returns true when the slice is exhausted.
pub(crate) fn budget_chunk(p: &mut Process, steps: &mut usize) -> bool {
    *steps += 1;
    if (*steps).is_multiple_of(ELEMS_PER_RED) {
        charge(p, 1);
        return p.ctx.reds_left <= 0;
    }
    false
}

/// What is made of a list, an element at a time ([`fold_list`]).
pub(crate) trait Fold: std::any::Any + Send + Sized {
    /// What a walk that goes on is known by: no other type's.
    const ID: usize;

    /// The list ends with `_end`: where to go on, if that is not the end of all.
    fn goes_on(&mut self, _end: Eterm) -> Result<Option<Eterm>, Exc> {
        Ok(None)
    }
}

struct Walk<S> {
    rest: Eterm,
    made: S,
}

impl<S: Fold> Walk<S> {
    /// Goes by as many elements as a reduction pays for; whether these were the last.
    #[inline]
    fn some(&mut self, step: &impl Fn(&mut S, Eterm, &mut Eterm) -> Result<(), Exc>) -> Result<bool, Exc> {
        for _ in 0..ELEMS_PER_RED {
            if self.rest.is_cons() {
                let element = self.rest.head();
                self.rest = self.rest.tail();
                step(&mut self.made, element, &mut self.rest)?;
            } else if let Some(rest) = self.made.goes_on(self.rest)? {
                self.rest = rest;
            } else {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Goes through `list` with `step`, giving up the turn whenever it is over: what `step` has made of
/// `first`, and how the list ends. `step` may also change what is left of the list. For a list there
/// is no bound on, of options for one. The builtin begins anew after each turn, so it has to come
/// here again without having done anything; the first few elements need no state for that.
#[inline]
pub(crate) fn fold_list<S: Fold>(
    p: &mut Process,
    list: Eterm,
    first: S,
    step: impl Fn(&mut S, Eterm, &mut Eterm) -> Result<(), Exc>,
) -> Result<(S, Eterm), Exc> {
    let mut walk = Walk { rest: list, made: first };
    if p.trap.is_none() && walk.some(&step)? {
        return Ok((walk.made, walk.rest));
    }
    fold_long(p, walk, step)
}

#[cold]
#[inline(never)]
fn fold_long<S: Fold>(
    p: &mut Process,
    walk: Walk<S>,
    step: impl Fn(&mut S, Eterm, &mut Eterm) -> Result<(), Exc>,
) -> Result<(S, Eterm), Exc> {
    // Without a state to go on with, [`fold_list`] has been by the first few.
    let mut gone = p.trap.is_none();
    let mut walk = take_trap(p, S::ID).map_or(walk, |walk| *walk);
    loop {
        if gone {
            charge(p, 1);
            if p.ctx.reds_left <= 0 {
                return Err(set_trap(p, S::ID, walk));
            }
        }
        gone = true;
        if walk.some(&step)? {
            return Ok((walk.made, walk.rest));
        }
    }
}

/// [`fold_list`] of a proper list, else `badarg`.
#[inline]
pub(crate) fn fold_options<S: Fold>(
    p: &mut Process,
    options: Eterm,
    first: S,
    step: impl Fn(&mut S, Eterm, &mut Eterm) -> Result<(), Exc>,
) -> Result<S, Exc> {
    let (made, end) = fold_list(p, options, first, step)?;
    if end.is_nil() { Ok(made) } else { Err(Exc::badarg()) }
}

/// A builtin in two parts. It goes through `options` in as many turns as that takes: `read` is given
/// each, and what is known so far, and nothing by which it could look at the world or change it. Then
/// `act` does all it has to do in one turn, once: it has no answer that asks for another.
#[inline]
pub(crate) fn read_then_act<S: Fold>(
    p: &mut Process,
    options: Eterm,
    first: S,
    read: fn(&mut S, Eterm) -> Result<(), BadArg>,
    act: impl FnOnce(&mut Process, S) -> Result<Eterm, BadArg>,
) -> BifResult {
    let known = fold_options(p, options, first, |known, option, _| read(known, option).map_err(|BadArg| Exc::badarg()))?;
    act(p, known).map_err(|BadArg| Exc::badarg())
}

/// Which of the names given to [`option_flags`] or [`option_switches`] hold, a bit for each.
struct Named(u32);

impl Fold for Named {
    const ID: usize = BIF_OPTION_NAMES;
}

impl Named {
    /// The same for each of the `N`, of which there is room for no more than there are bits.
    fn each<const N: usize>(&self) -> [bool; N] {
        const { assert!(N <= u32::BITS as usize) };
        std::array::from_fn(|i| self.0 >> i & 1 != 0)
    }

    fn set(&mut self, i: usize, holds: bool) {
        self.0 = self.0 & !(1 << i) | u32::from(holds) << i;
    }
}

/// Whether the list `options` has each of `names`. `badarg` for any other option or an improper list.
#[inline]
pub(crate) fn option_flags<const N: usize>(p: &mut Process, options: Eterm, names: [Eterm; N]) -> Result<[bool; N], Exc> {
    if options.is_nil() {
        return Ok([false; N]);
    }
    let given = fold_options(p, options, Named(0), |given, option, _| {
        let i = names.iter().position(|&name| name == option).ok_or_else(Exc::badarg)?;
        given.set(i, true);
        Ok(())
    })?;
    Ok(given.each())
}

/// What the list `options` of `{Name, Bool}` says for each of `names`, given with what holds without
/// it; the last one counts. `badarg` for any other option or an improper list.
pub(crate) fn option_switches<const N: usize>(p: &mut Process, options: Eterm, names: [(Eterm, bool); N]) -> Result<[bool; N], Exc> {
    let mut first = Named(0);
    names.iter().enumerate().for_each(|(i, &(_, holds))| first.set(i, holds));
    let said = fold_options(p, options, first, |said, option, _| {
        let &[key, value] = (if option.is_tuple() { option.tuple_elems() } else { &[] }) else {
            return Err(Exc::badarg());
        };
        let i = names.iter().position(|&(name, _)| name == key).ok_or_else(Exc::badarg)?;
        said.set(i, bool_arg(value)?);
        Ok(())
    })?;
    Ok(said.each())
}

fn b_length(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut st = take_trap::<LenState>(p, BIF_LENGTH)
        .map(|b| *b)
        .unwrap_or(LenState { cur: a[0], n: 0 });
    let mut steps = 0;
    while st.cur.is_cons() {
        st.cur = st.cur.tail();
        st.n += 1;
        if budget_chunk(p, &mut steps) && st.cur.is_cons() {
            return Err(set_trap(p, BIF_LENGTH, st));
        }
    }
    if !st.cur.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::small(st.n as i64))
}
fn b_hd(_: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0].is_cons() {
        Ok(a[0].head())
    } else {
        Err(Exc::badarg())
    }
}
fn b_tl(_: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0].is_cons() {
        Ok(a[0].tail())
    } else {
        Err(Exc::badarg())
    }
}

struct RevState {
    cur: Eterm,
    acc: Eterm,
}
fn b_reverse2(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut st = if p.trap.is_none() {
        if a[0].is_nil() {
            return Ok(a[1]);
        }
        RevState {
            cur: a[0],
            acc: a[1],
        }
    } else {
        take_trap::<RevState>(p, BIF_REVERSE)
            .map(|b| *b)
            .unwrap_or(RevState {
                cur: a[0],
                acc: a[1],
            })
    };
    let mut steps = 0usize;
    // Fast path: write cons cells directly onto the young heap without per-element
    // `make_cons` / `budget_chunk` calls; fall through to the overflow/trapping loop
    // only when young space runs low.
    let mut top = p.ctx.heap_top();
    let limit = p.ctx.heap_limit();
    while st.cur.is_cons() && (limit as usize).saturating_sub(top as usize) >= 16 {
        let cell = top;
        // SAFETY: `limit - top >= 16` guarantees two writable words on the young heap.
        unsafe {
            top = top.add(2);
            *cell = st.cur.head().0;
            *cell.add(1) = st.acc.0;
        }
        st.acc = Eterm::make_cons(cell);
        st.cur = st.cur.tail();
        steps += 1;
        if steps.is_multiple_of(ELEMS_PER_RED) {
            p.ctx.set_heap_top(top);
            charge(p, 1);
            if p.ctx.reds_left <= 0 && st.cur.is_cons() {
                return Err(set_trap(p, BIF_REVERSE, st));
            }
        }
    }
    p.ctx.set_heap_top(top);
    while st.cur.is_cons() {
        st.acc = heap::make_cons(p, st.cur.head(), st.acc);
        st.cur = st.cur.tail();
        if budget_chunk(p, &mut steps) && st.cur.is_cons() {
            return Err(set_trap(p, BIF_REVERSE, st));
        }
    }
    if !st.cur.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(st.acc)
}
fn b_reverse1(p: &mut Process, a: &[Eterm]) -> BifResult {
    b_reverse2(p, &[a[0], Eterm::NIL])
}
fn b_member(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut cur = take_trap::<Eterm>(p, BIF_MEMBER)
        .map(|b| *b)
        .unwrap_or(a[1]);
    let mut steps = 0;
    while cur.is_cons() {
        match p.equal(cur.head(), a[0], true) {
            Some(false) => {}
            Some(true) => return Ok(Eterm::TRUE),
            None => return Err(set_trap(p, BIF_MEMBER, cur)),
        }
        cur = cur.tail();
        if budget_chunk(p, &mut steps) && cur.is_cons() {
            return Err(set_trap(p, BIF_MEMBER, cur));
        }
    }
    if !cur.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::FALSE)
}
fn b_keyfind(p: &mut Process, a: &[Eterm]) -> BifResult {
    let n = as_usize(a[1])?;
    if n == 0 {
        return Err(Exc::badarg());
    }
    let mut cur = take_trap::<Eterm>(p, BIF_KEYFIND)
        .map(|b| *b)
        .unwrap_or(a[2]);
    let mut steps = 0;
    while cur.is_cons() {
        let h = cur.head();
        if h.is_tuple() {
            let e = h.tuple_elems();
            if e.len() >= n {
                match p.equal(e[n - 1], a[0], false) {
                    Some(false) => {}
                    Some(true) => return Ok(h),
                    None => return Err(set_trap(p, BIF_KEYFIND, cur)),
                }
            }
        }
        cur = cur.tail();
        if budget_chunk(p, &mut steps) && cur.is_cons() {
            return Err(set_trap(p, BIF_KEYFIND, cur));
        }
    }
    if !cur.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::FALSE)
}
fn b_keymember(p: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(b_keyfind(p, a)? != Eterm::FALSE))
}
fn b_keysearch(p: &mut Process, a: &[Eterm]) -> BifResult {
    let r = b_keyfind(p, a)?;
    if r == Eterm::FALSE {
        return Ok(r);
    }
    Ok(heap::make_tuple(p, &[crate::atom!("value"), r]))
}
/// `erlang:'++'/2`, as in ERTS: measure the left list (it must be proper), then copy its
/// cells straight onto the process heap ending in the right operand. `L ++ []` is `L`
/// itself. Charged one reduction per `ELEMS_PER_RED` cells walked.
// Saved terms point into the process's non-moving heap. While a trap is
// installed, GC and the persistent-term literal sweep both defer collection.
struct AppendState {
    left: Eterm,
    list: heap::ListBuilder,
}

fn b_append(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut state = take_trap::<AppendState>(p, BIF_APPEND)
        .map(|state| *state)
        .unwrap_or_else(|| AppendState {
            left: a[0],
            list: heap::ListBuilder::new(),
        });
    let mut steps = 0;
    while state.left.is_cons() {
        if !a[1].is_nil() {
            state.list.push(p, state.left.head());
        }
        state.left = state.left.tail();
        if budget_chunk(p, &mut steps) && state.left.is_cons() {
            return Err(set_trap(p, BIF_APPEND, state));
        }
    }
    if !state.left.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(if a[1].is_nil() {
        a[0]
    } else {
        state.list.finish(a[1])
    })
}

struct SubtractState {
    left: Eterm,
    right: Eterm,
    counts: Keyed<usize>,
    list: heap::ListBuilder,
}

fn b_subtract(p: &mut Process, a: &[Eterm]) -> BifResult {
    /// What it is known by, and how often it is there, if it is.
    fn find(p: &mut Process, counts: &mut Keyed<usize>, value: Eterm) -> Option<Place> {
        let mut room = term::A_LOOK;
        let hash = if value.is_word_only_immed() { Some(value.0) } else { term::hash_at_a_look(value, map::KEY_SEED, &mut room) };
        charge(p, ((term::A_LOOK - room) / crate::scope::PER_RED) as i64);
        hash.and_then(|hash| counts.glimpse(value, hash))
            .or_else(|| counts.find(value, hash, map::KEY_SEED, |hash| hash, &mut term::Turn::new(p)))
    }
    let mut state = take_trap::<SubtractState>(p, BIF_SUBTRACT)
        .map(|state| *state)
        .unwrap_or_else(|| SubtractState {
            left: a[0],
            right: a[1],
            counts: Default::default(),
            list: heap::ListBuilder::new(),
        });
    let mut steps = 0;
    while state.right.is_cons() {
        let value = state.right.head();
        let Some(place) = find(p, &mut state.counts, value) else {
            return Err(set_trap(p, BIF_SUBTRACT, state));
        };
        match state.counts.get_mut(place) {
            Some(count) => *count += 1,
            None => _ = state.counts.put(place, value, 1),
        }
        state.right = state.right.tail();
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_SUBTRACT, state));
        }
    }
    if !state.right.is_nil() {
        return Err(Exc::badarg());
    }
    // Each occurrence in the right operand removes the first remaining exact
    // match, so one count per exact key suffices when scanning left to right.
    while state.left.is_cons() {
        let value = state.left.head();
        let Some(place) = find(p, &mut state.counts, value) else {
            return Err(set_trap(p, BIF_SUBTRACT, state));
        };
        match state.counts.get_mut(place) {
            Some(1) => state.counts.remove(place),
            Some(count) => *count -= 1,
            None => state.list.push(p, value),
        }
        state.left = state.left.tail();
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_SUBTRACT, state));
        }
    }
    if !state.left.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(state.list.finish(Eterm::NIL))
}

// ---- atoms, strings, numbers ----
fn b_atom_to_list(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_atom() {
        return Err(Exc::badarg());
    }
    let s = atom::name(a[0].atom_id()).unwrap_or("");
    Ok(heap::make_charlist(p, s))
}
/// The encoding argument of `atom_to_binary/2`, `binary_to_atom/2` and
/// `binary_to_existing_atom/2`: `true` for `latin1`, `false` for `utf8` / `unicode` (and the
/// one-argument forms); anything else is `badarg`, as in OTP 29.1.2.
fn latin1_arg(a: &[Eterm]) -> Result<bool, Exc> {
    match a.get(1) {
        None => Ok(false),
        Some(&e) if e == atom::atom("latin1") => Ok(true),
        Some(&e) if e == atom::atom("utf8") || e == atom::atom("unicode") => Ok(false),
        Some(_) => Err(Exc::badarg()),
    }
}
fn b_atom_to_binary(p: &mut Process, a: &[Eterm]) -> BifResult {
    let latin1 = latin1_arg(a)?;
    if !a[0].is_atom() {
        return Err(Exc::badarg());
    }
    let s = atom::name(a[0].atom_id()).unwrap_or("");
    if !latin1 {
        return Ok(heap::make_binary(p, s.as_bytes()));
    }
    // latin1: one byte per character; a character above 255 has no latin1 byte.
    let bytes = s
        .chars()
        .map(|c| u8::try_from(u32::from(c)).map_err(|_| Exc::badarg()))
        .collect::<Result<Vec<u8>, Exc>>()?;
    Ok(heap::make_binary(p, &bytes))
}
/// The characters of a charlist, of which an atom has no more than [`atom::MAX_ATOM_CHARS`]: beyond
/// them nothing is looked at, and it is a `system_limit` whatever is there.
fn atom_text(t: Eterm) -> Result<String, Exc> {
    let mut s = String::with_capacity(SMALL_INT_TEXT);
    let mut cur = t;
    for _ in 0..atom::MAX_ATOM_CHARS {
        if !cur.is_cons() {
            break;
        }
        let c = cur.head().as_small().and_then(|c| char::from_u32(u32::try_from(c).ok()?));
        s.push(c.ok_or_else(Exc::badarg)?);
        cur = cur.tail();
    }
    if cur.is_cons() {
        return Err(Exc::system_limit());
    }
    if cur.is_nil() { Ok(s) } else { Err(Exc::badarg()) }
}
/// The bytes of a binary, if there are no more than `most`; `badarg` for anything else, `long`
/// for a longer one.
#[inline]
fn bytes_within(t: Eterm, most: usize, long: Exc) -> Result<std::borrow::Cow<'static, [u8]>, Exc> {
    match crate::binary::as_bytes(t) {
        Some(bytes) if bytes.len() <= most => Ok(bytes.into()),
        _ => other_bytes_within(t, most, long),
    }
}
#[cold]
#[inline(never)]
fn other_bytes_within(t: Eterm, most: usize, long: Exc) -> Result<std::borrow::Cow<'static, [u8]>, Exc> {
    if !t.is_binary() {
        Err(Exc::badarg())
    } else if crate::binary::byte_size(t) as usize > most {
        Err(long)
    } else {
        Ok(crate::binary::to_bytes(t).into())
    }
}
/// What is wrong with a name that is no UTF-8 from byte `valid` on.
fn atom_fault(bytes: &[u8], valid: usize) -> Exc {
    let chars = String::from_utf8_lossy(&bytes[..valid]).chars().count();
    if chars < atom::MAX_ATOM_CHARS { Exc::badarg() } else { Exc::system_limit() }
}
/// The atom called `name`. What cannot be an atom is none that exists: that is always `badarg`.
#[inline]
fn to_atom(name: Result<&str, Exc>, existing: bool) -> BifResult {
    if existing {
        return name.ok().and_then(atom::lookup_existing).map(Eterm::from_atom).ok_or_else(Exc::badarg);
    }
    atom::try_intern(name?).map(Eterm::from_atom).map_err(|_| Exc::system_limit())
}
/// The same of the text of a binary. One that is too long for an atom in any case is not looked at.
fn atom_of_binary(t: Eterm, latin1: bool, existing: bool) -> BifResult {
    let widest = if latin1 { 1 } else { char::MAX.len_utf8() };
    let bytes = match bytes_within(t, widest * atom::MAX_ATOM_CHARS, Exc::system_limit()) {
        Ok(bytes) => bytes,
        Err(e) => return to_atom(Err(e), existing),
    };
    if latin1 {
        // Each byte is the character of that code point.
        return to_atom(Ok(&bytes.iter().map(|&b| char::from(b)).collect::<String>()), existing);
    }
    to_atom(std::str::from_utf8(&bytes).map_err(|e| atom_fault(&bytes, e.valid_up_to())), existing)
}
fn b_list_to_atom(_: &mut Process, a: &[Eterm]) -> BifResult {
    to_atom(atom_text(a[0]).as_deref().map_err(|&e| e), false)
}
fn b_list_to_existing_atom(_: &mut Process, a: &[Eterm]) -> BifResult {
    to_atom(atom_text(a[0]).as_deref().map_err(|&e| e), true)
}
fn b_binary_to_atom(_: &mut Process, a: &[Eterm]) -> BifResult {
    atom_of_binary(a[0], latin1_arg(a)?, false)
}
fn b_binary_to_existing_atom(_: &mut Process, a: &[Eterm]) -> BifResult {
    atom_of_binary(a[0], latin1_arg(a)?, true)
}
fn radix_arg(a: &[Eterm]) -> Result<u32, Exc> {
    if a.len() < 2 {
        return Ok(10);
    }
    let r = as_usize(a[1])?;
    if (2..=36).contains(&r) {
        Ok(r as u32)
    } else {
        Err(Exc::badarg())
    }
}
// Space for the sign and up to 64 digits at the smallest supported radix.
const SMALL_INT_TEXT: usize = i64::BITS as usize + 1;

#[inline(always)]
fn write_small_int(i: i64, radix: u64, buf: &mut [u8; SMALL_INT_TEXT]) -> &[u8] {
    let digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
    let mut n = i.unsigned_abs();
    let mut start = buf.len();
    loop {
        start -= 1;
        buf[start] = digits[(n % radix) as usize];
        n /= radix;
        if n == 0 {
            break;
        }
    }
    if i < 0 {
        start -= 1;
        buf[start] = b'-';
    }
    &buf[start..]
}

fn small_int_text(i: i64, radix: u32, buf: &mut [u8; SMALL_INT_TEXT]) -> &[u8] {
    if radix == 10 {
        write_small_int(i, 10, buf)
    } else {
        write_small_int(i, u64::from(radix), buf)
    }
}

fn b_integer_to_list(p: &mut Process, a: &[Eterm]) -> BifResult {
    let r = radix_arg(a)?;
    if let Some(i) = a[0].as_small() {
        let mut buf = [0; SMALL_INT_TEXT];
        return Ok(heap::make_bytelist(p, small_int_text(i, r, &mut buf)));
    }
    crate::bignum::to_list(p, a[0], r)
}
fn b_integer_to_binary(p: &mut Process, a: &[Eterm]) -> BifResult {
    let r = radix_arg(a)?;
    if let Some(i) = a[0].as_small() {
        if r == 10 && (0..=9).contains(&i) {
            return Ok(heap::make_binary(p, &[b'0' + i as u8]));
        }
        let mut buf = [0; SMALL_INT_TEXT];
        return Ok(heap::make_binary(p, small_int_text(i, r, &mut buf)));
    }
    crate::bignum::to_binary(p, a[0], r)
}
fn parse_int(p: &mut Process, bytes: &[u8], r: u32) -> BifResult {
    if bytes.len() <= SMALL_INT_TEXT {
        use std::num::IntErrorKind::{NegOverflow, PosOverflow};
        let s = std::str::from_utf8(bytes).map_err(|_| Exc::badarg())?;
        let parsed = if r == 10 {
            s.parse::<i64>()
        } else {
            i64::from_str_radix(s, r)
        };
        match parsed {
            Ok(i) => {
                if let Some(t) = Eterm::from_small(i) {
                    return Ok(t);
                }
            }
            Err(e) if matches!(e.kind(), PosOverflow | NegOverflow) => {}
            Err(_) => return Err(Exc::badarg()),
        }
    }
    Int::parse(bytes, r)?.to_term_checked(p)
}
fn b_list_to_integer(p: &mut Process, a: &[Eterm]) -> BifResult {
    let r = radix_arg(a)?;
    let mut cur = a[0];
    let mut buf = [0; SMALL_INT_TEXT];
    let mut len = 0;
    while len < buf.len() && cur.is_cons() {
        buf[len] = cur
            .head()
            .as_small()
            .and_then(|n| u8::try_from(n).ok())
            .ok_or_else(Exc::badarg)?;
        len += 1;
        cur = cur.tail();
    }
    if cur.is_nil() {
        return parse_integer_bytes(p, &buf[..len], r);
    }
    crate::bignum::parse_list(p, a[0], r)
}
fn parse_integer_bytes(p: &mut Process, bytes: &[u8], radix: u32) -> BifResult {
    // Up to 17 decimal digits (99_999_999_999_999_999 < 2^59 - 1 = MAX_SMALL) always fit in a
    // tagged small integer without UTF-8 validation or generic radix parsing.
    if radix == 10 && !bytes.is_empty() && bytes.len() <= 17 {
        let (neg, digits) = match bytes[0] {
            b'-' => (true, &bytes[1..]),
            b'+' => (false, &bytes[1..]),
            _ => (false, bytes),
        };
        if !digits.is_empty() {
            let mut acc = 0i64;
            for &b in digits {
                let d = b.wrapping_sub(b'0');
                if d > 9 {
                    return Err(Exc::badarg());
                }
                acc = acc * 10 + d as i64;
            }
            return Ok(Eterm::small(if neg { -acc } else { acc }));
        }
        return Err(Exc::badarg());
    }
    parse_int(p, bytes, radix)
}

fn b_binary_to_integer(p: &mut Process, a: &[Eterm]) -> BifResult {
    let r = radix_arg(a)?;
    let bin = a[0];
    if let Some(bytes) = crate::binary::as_bytes(bin) {
        if bytes.len() <= SMALL_INT_TEXT {
            return parse_integer_bytes(p, bytes, r);
        }
        return crate::bignum::parse_binary(p, bin, r);
    }
    parse_unaligned_binary_int(p, bin, r)
}

#[cold]
fn parse_unaligned_binary_int(p: &mut Process, bin: Eterm, r: u32) -> BifResult {
    if !bin.is_bitstring() {
        return Err(Exc::badarg());
    }
    let (base, off, bits) = crate::binary::parts(bin);
    if !bits.is_multiple_of(8) {
        return Err(Exc::badarg());
    }
    let len = (bits / 8) as usize;
    let mut scratch = [0; SMALL_INT_TEXT];
    if let Some(bytes) = scratch.get_mut(..len) {
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = crate::binary::read_bits(base, off + 8 * i as u64, 8) as u8;
        }
        return parse_integer_bytes(p, bytes, r);
    }
    crate::bignum::parse_binary(p, bin, r)
}
fn b_list_to_float(p: &mut Process, a: &[Eterm]) -> BifResult {
    if p.trap.is_some() {
        return parse_long_float(p, a[0], next_of_list);
    }
    let mut buf = [0; SMALL_INT_TEXT];
    let (mut len, mut rest) = (0, a[0]);
    while len < buf.len() && rest.is_cons() {
        buf[len] = list_byte(rest).ok_or_else(Exc::badarg)?;
        len += 1;
        rest = rest.tail();
    }
    if rest.is_cons() {
        return parse_long_float(p, a[0], next_of_list);
    }
    if !rest.is_nil() {
        return Err(Exc::badarg());
    }
    short_float(p, &buf[..len])
}
#[inline]
fn short_float(p: &mut Process, text: &[u8]) -> BifResult {
    let f = std::str::from_utf8(text).ok().and_then(parse_float_text).ok_or_else(Exc::badarg)?;
    Ok(heap::make_float(p, f))
}
fn b_binary_to_float(p: &mut Process, a: &[Eterm]) -> BifResult {
    match crate::binary::as_bytes(a[0]) {
        Some(bytes) if bytes.len() <= SMALL_INT_TEXT => short_float(p, bytes),
        _ if !a[0].is_binary() => Err(Exc::badarg()),
        _ => parse_long_float(p, a[0], next_of_binary),
    }
}
// ---- binaries ----
fn b_byte_size(_: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_bitstring() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::small(crate::binary::byte_size(a[0]) as i64))
}
fn b_bit_size(_: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_bitstring() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::small(crate::binary::bit_size(a[0]) as i64))
}
struct BinaryListState {
    first: usize,
    end: usize,
    list: Eterm,
}

fn b_binary_to_list(p: &mut Process, a: &[Eterm]) -> BifResult {
    bytes_to_list(p, a[0], |_| {
        if !a[0].is_binary() {
            return Err(Exc::badarg());
        }
        let size = crate::binary::byte_size(a[0]) as usize;
        if a.len() == 3 {
            let first = as_usize(a[1])?;
            let end = as_usize(a[2])?;
            if first == 0 || end < first || end > size {
                return Err(Exc::badarg());
            }
            Ok((first - 1, end, Eterm::NIL))
        } else {
            Ok((0, size, Eterm::NIL))
        }
    })
}

/// Preemptible list of bytes `first..end` of bitstring `bin` ending in `tail`, built
/// backwards in chunks; `init` validates the arguments on the first call and returns
/// `(first, end, tail)`. The engine of `binary_to_list/1,3`, `binary:bin_to_list/1,2,3`
/// and `bitstring_to_list/1`.
pub(crate) fn bytes_to_list(
    p: &mut Process,
    bin: Eterm,
    init: impl FnOnce(&mut Process) -> Result<(usize, usize, Eterm), Exc>,
) -> BifResult {
    const BYTES_PER_RED: usize = ELEMS_PER_RED * 4;
    let resumed = if p.trap.is_some() {
        take_trap::<BinaryListState>(p, BIF_BINARY_TO_LIST)
    } else {
        None
    };
    let mut state = if let Some(state) = resumed {
        *state
    } else {
        let (first, end, list) = init(p)?;
        // A short proper list is built in one piece.
        let len = end - first;
        if len <= 16 * BYTES_PER_RED && list.is_nil() {
            charge(p, (len / BYTES_PER_RED) as i64);
            if let Some(bytes) = crate::binary::as_bytes(bin) {
                return Ok(heap::make_bytelist(p, &bytes[first..end]));
            }
            let mut buf = [0; 16 * BYTES_PER_RED];
            let bytes = crate::bulk::bytes_at(bin, first, &mut buf[..len]);
            return Ok(heap::make_bytelist(p, bytes));
        }
        BinaryListState { first, end, list }
    };
    let mut packed = [0; BYTES_PER_RED];
    while state.end > state.first {
        let first = state.end.saturating_sub(BYTES_PER_RED).max(state.first);
        let bytes = crate::bulk::bytes_at(bin, first, &mut packed[..state.end - first]);
        let mut elems = [Eterm::NIL; BYTES_PER_RED];
        for (elem, &byte) in elems.iter_mut().zip(bytes) {
            *elem = Eterm::small(i64::from(byte));
        }
        state.list = heap::make_list_with_tail(p, &elems[..bytes.len()], state.list);
        state.end = first;
        if bytes.len() == BYTES_PER_RED {
            charge(p, 1);
            if p.ctx.reds_left <= 0 && state.end > state.first {
                return Err(set_trap(p, BIF_BINARY_TO_LIST, state));
            }
        }
    }
    Ok(state.list)
}

// Most iolists finish within these inline buffers. Deep or large inputs spill
// into a Vec, which also lets a trapped traversal resume at arbitrary depth.
struct IoBuffer<T, const N: usize> {
    inline: [core::mem::MaybeUninit<T>; N],
    len: usize,
    spill: Vec<T>,
}

impl<T: Copy, const N: usize> IoBuffer<T, N> {
    fn new() -> Self {
        Self {
            inline: [core::mem::MaybeUninit::uninit(); N],
            len: 0,
            spill: Vec::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.len == 0 && self.spill.is_empty()
    }

    fn inline_values(&self) -> &[T] {
        // Every element in 0..len was initialized by extend or push.
        unsafe { core::slice::from_raw_parts(self.inline.as_ptr().cast(), self.len) }
    }

    fn extend(&mut self, values: &[T]) {
        if self.spill.capacity() != 0 {
            self.spill.extend_from_slice(values);
        } else if values.len() <= N - self.len {
            unsafe {
                core::ptr::copy_nonoverlapping(
                    values.as_ptr(),
                    self.inline.as_mut_ptr().add(self.len).cast(),
                    values.len(),
                );
            }
            self.len += values.len();
        } else {
            self.spill_inline(values.len());
            self.spill.extend_from_slice(values);
        }
    }

    fn spill_inline(&mut self, additional: usize) {
        self.spill.reserve((self.len + additional).max(2 * N));
        // Only the initialized inline prefix is transferred.
        let inline = unsafe { core::slice::from_raw_parts(self.inline.as_ptr().cast(), self.len) };
        self.spill.extend_from_slice(inline);
        self.len = 0;
    }

    fn push(&mut self, value: T) {
        if self.spill.capacity() != 0 {
            self.spill.push(value);
        } else if self.len < N {
            self.inline[self.len].write(value);
            self.len += 1;
        } else {
            self.extend(core::slice::from_ref(&value));
        }
    }

    fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            self.spill.pop()
        } else {
            self.len -= 1;
            Some(unsafe { self.inline[self.len].assume_init_read() })
        }
    }
}

impl<const N: usize> IoBuffer<u8, N> {
    fn extend_unaligned(&mut self, bytes: &[u8], shift: u32) {
        let mut packed = bytes
            .windows(2)
            .map(|pair| (pair[0] << shift) | (pair[1] >> (8 - shift)));
        if self.spill.capacity() == 0 {
            let n = packed.len().min(N - self.len);
            for (slot, byte) in self.inline[self.len..self.len + n]
                .iter_mut()
                .zip(packed.by_ref())
            {
                slot.write(byte);
            }
            self.len += n;
            if packed.len() == 0 {
                return;
            }
            self.spill_inline(packed.len());
        }
        self.spill.extend(packed);
    }
}

struct IoState {
    out: IoBuffer<u8, IOLIST_OUTPUT_INLINE>,
    stack: IoBuffer<Eterm, SMALL_IOLIST_TAILS>,
    segments: heap::ListBuilder,
    binary_offset: usize,
    presize: Presize,
    sizing: crate::bulk::OutputSizing,
}

/// Output bytes after which, with [`crate::bulk::OutputSizing::MeasureFirst`], the rest of
/// the input is measured and the output buffer grown once to its exact length (smaller
/// outputs just grow). With `GrowThenJoin` the buffer keeps doubling.
const PRESIZE_BYTES: usize = 1 << 20;

enum Presize {
    Pending,
    Measuring(Box<crate::bulk::IoSize>),
    Done,
}

impl IoState {
    fn new(
        out: IoBuffer<u8, IOLIST_OUTPUT_INLINE>,
        stack: IoBuffer<Eterm, SMALL_IOLIST_TAILS>,
        sizing: crate::bulk::OutputSizing,
    ) -> Self {
        Self {
            out,
            stack,
            segments: heap::ListBuilder::new(),
            binary_offset: 0,
            presize: Presize::Pending,
            sizing,
        }
    }

    #[inline(always)]
    fn needs_presize(&self) -> bool {
        self.sizing == crate::bulk::OutputSizing::MeasureFirst
            && self.out.spill.len() >= PRESIZE_BYTES
            && !matches!(self.presize, Presize::Done)
    }

    /// Measures what is left (`cur`, the pending tails, less the copied part of a binary in
    /// progress; for an iovec only the bytes before the next kept segment) and reserves it
    /// exactly. False when the slice ran out first: push `cur` and trap.
    fn presize(&mut self, p: &mut Process, cur: Eterm, iovec: bool) -> Result<bool, Exc> {
        use crate::bulk::{IoSize, IoWalk, Measure};

        if matches!(self.presize, Presize::Pending) {
            // The walk pops the inline tails before the spilled ones.
            let mut tails = Vec::with_capacity(self.stack.len + self.stack.spill.len());
            tails.extend_from_slice(&self.stack.spill);
            tails.extend_from_slice(self.stack.inline_values());
            let measure = if iovec { Measure::IovecRun } else { Measure::Bytes };
            let walk = IoWalk::resume(cur, &tails, false);
            self.presize = Presize::Measuring(Box::new(IoSize::new(walk, measure)));
        }
        if let Presize::Measuring(size) = &mut self.presize {
            let Some(total) = size.run(p)? else {
                return Ok(false);
            };
            let rest = usize::try_from(total)
                .ok()
                .and_then(|total| total.checked_sub(self.binary_offset))
                .ok_or_else(Exc::system_limit)?;
            if !crate::scope::has_room(rest) {
                return Err(Exc::system_limit());
            }
            self.out
                .spill
                .try_reserve_exact(rest)
                .map_err(|_| Exc::system_limit())?;
            self.presize = Presize::Done;
        }
        Ok(true)
    }

    /// Returns whether more of this binary remains to be copied.
    fn append_binary(
        &mut self,
        p: &mut Process,
        term: Eterm,
        bytes: &[u8],
        shift: u32,
        iovec: bool,
    ) -> bool {
        const COPY_BYTES: usize = crate::bulk::COPY_BYTES_PER_RED;
        let extra = usize::from(shift != 0);
        let len = bytes.len() - extra;
        if shift == 0 && iovec && len > 512 {
            self.flush(p);
            self.segments.push(p, term);
            return false;
        }
        let start = self.binary_offset;
        let end = if len > INLINE_IOLIST_BYTES {
            (start + COPY_BYTES).min(len)
        } else {
            len
        };
        if shift != 0 {
            self.out.extend_unaligned(&bytes[start..end + extra], shift);
        } else {
            self.out.extend(&bytes[start..end]);
        }
        if end < len {
            self.binary_offset = end;
            true
        } else {
            self.binary_offset = 0;
            false
        }
    }

    fn take_binary(&mut self, p: &mut Process) -> Eterm {
        if self.out.spill.is_empty() {
            let term = heap::make_binary(p, self.out.inline_values());
            self.out.len = 0;
            term
        } else {
            heap::make_binary_from_vec(p, core::mem::take(&mut self.out.spill))
        }
    }

    fn flush(&mut self, p: &mut Process) {
        if !self.out.is_empty() {
            let binary = self.take_binary(p);
            self.segments.push(p, binary);
            self.presize = Presize::Pending;
        }
    }
}

/// `iolist_to_binary/1` — preemptible.
fn b_iolist_to_binary(p: &mut Process, a: &[Eterm]) -> BifResult {
    iolist_to_output(p, a[0], false)
}

/// `erlang:list_to_binary/1` and `binary:list_to_bin/1`: a list only, not a binary.
fn b_list_to_binary(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_list() {
        return Err(Exc::badarg());
    }
    b_iolist_to_binary(p, a)
}

fn b_iolist_to_iovec(p: &mut Process, a: &[Eterm]) -> BifResult {
    iolist_to_output(p, a[0], true)
}

// A trapped walk owns its output and pending terms. Keep its inline size
// independent of the temporary OS-stack buffers used before the first trap.
const IOLIST_OUTPUT_INLINE: usize = 2 * crate::term::HEAP_BIN_LIMIT;
const INLINE_IOLIST_STEPS: usize = 512;
const INLINE_IOLIST_BYTES: usize = 4096;
const INLINE_IOLIST_TAILS: usize = 64;
const SMALL_IOLIST_TAILS: usize = 16;
const SMALL_IOLIST_WORDS: usize = 2 + crate::term::HEAP_BIN_LIMIT / 8;

/// Copies `n` non-overlapping bytes from `src` to `dst`, avoiding libc `memmove`/`memcpy`
/// PLT calls for small (<= 16 B) iolist chunks.
#[inline(always)]
unsafe fn copy_small_bytes(src: *const u8, dst: *mut u8, n: usize) {
    if n <= 8 {
        if n >= 4 {
            dst.cast::<u32>()
                .write_unaligned(src.cast::<u32>().read_unaligned());
            dst.add(n - 4)
                .cast::<u32>()
                .write_unaligned(src.add(n - 4).cast::<u32>().read_unaligned());
        } else if n >= 2 {
            dst.cast::<u16>()
                .write_unaligned(src.cast::<u16>().read_unaligned());
            *dst.add(n - 1) = *src.add(n - 1);
        } else if n == 1 {
            *dst = *src;
        }
    } else if n <= 16 {
        dst.cast::<u64>()
            .write_unaligned(src.cast::<u64>().read_unaligned());
        dst.add(n - 8)
            .cast::<u64>()
            .write_unaligned(src.add(n - 8).cast::<u64>().read_unaligned());
    } else {
        core::ptr::copy_nonoverlapping(src, dst, n);
    }
}

/// Bounded iterative iolist walker shared by the direct-to-nursery (`<= HEAP_BIN_LIMIT`)
/// and medium stack-buffer (`<= INLINE_IOLIST_BYTES`) fast paths.
///
/// # Safety
/// `dst` must point to at least `MAX_BYTES` writable bytes, with `*len <= MAX_BYTES` and
/// `*tail_count <= MAX_TAILS` (and `tails[..*tail_count]` initialized).
#[inline(always)]
unsafe fn walk_bounded_iolist<
    const MAX_BYTES: usize,
    const MAX_TAILS: usize,
    const SMALL_COPY: bool,
>(
    dst: *mut u8,
    tails: &mut [core::mem::MaybeUninit<Eterm>; MAX_TAILS],
    tail_count: &mut usize,
    len: &mut usize,
    steps: &mut usize,
    cur: &mut Eterm,
    limit: usize,
) -> bool {
    const BYTE_SMALL_MASK: u64 = !(255u64 << abi::SMALL_SHIFT);
    const _: () = assert!(abi::TAG_SMALL_MASK == (1u64 << abi::SMALL_SHIFT) - 1);

    'walk: loop {
        while cur.is_cons() {
            if *steps == limit {
                break 'walk false;
            }
            let head = cur.head();
            let tail = cur.tail();
            if (head.0 ^ abi::TAG_SMALL) & BYTE_SMALL_MASK == 0 {
                if *len == MAX_BYTES {
                    break 'walk false;
                }
                *dst.add(*len) = (head.0 >> abi::SMALL_SHIFT) as u8;
                *len += 1;
                *cur = tail;
            } else if head.is_cons() {
                if !tail.is_nil() {
                    if *tail_count == MAX_TAILS {
                        break 'walk false;
                    }
                    tails.get_unchecked_mut(*tail_count).write(tail);
                    *tail_count += 1;
                }
                *cur = head;
            } else if head.is_nil() {
                *cur = tail;
            } else {
                // The cons and its binary head consume two logical steps.
                if *steps + 1 == limit {
                    break 'walk false;
                }
                // Fast path for byte-aligned HDR_HEAP_BIN (>90% of JSON/protocol iolist chunks),
                // avoiding `binary::as_bytes` subtag dispatch on every chunk.
                if head.is_boxed() && head.subtag() == abi::HDR_HEAP_BIN {
                    let bits = head.word(0);
                    if bits & 7 == 0 {
                        let n = (bits >> 3) as usize;
                        if n > MAX_BYTES - *len {
                            break 'walk false;
                        }
                        if n != 0 {
                            let src = head
                                .boxed_ptr()
                                .add(beamc_core::abi_names::term_layout::HEAP_BIN_DATA)
                                as *const u8;
                            if SMALL_COPY {
                                copy_small_bytes(src, dst.add(*len), n);
                            } else {
                                core::ptr::copy_nonoverlapping(src, dst.add(*len), n);
                            }
                            *len += n;
                        }
                        *steps += 2;
                        *cur = tail;
                        continue;
                    }
                    break 'walk false;
                }
                let Some(bytes) = crate::binary::as_bytes(head) else {
                    break 'walk false;
                };
                if bytes.len() > MAX_BYTES - *len {
                    break 'walk false;
                }
                if !bytes.is_empty() {
                    if SMALL_COPY {
                        copy_small_bytes(bytes.as_ptr(), dst.add(*len), bytes.len());
                    } else {
                        core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst.add(*len), bytes.len());
                    }
                    *len += bytes.len();
                }
                *steps += 1;
                *cur = tail;
            }
            *steps += 1;
        }
        if !cur.is_nil() {
            if *steps == limit {
                break false;
            }
            let Some(bytes) = crate::binary::as_bytes(*cur) else {
                break false;
            };
            if bytes.len() > MAX_BYTES - *len {
                break false;
            }
            if !bytes.is_empty() {
                if SMALL_COPY {
                    copy_small_bytes(bytes.as_ptr(), dst.add(*len), bytes.len());
                } else {
                    core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst.add(*len), bytes.len());
                }
                *len += bytes.len();
            }
            *steps += 1;
        }
        if *tail_count == 0 {
            break true;
        }
        *tail_count -= 1;
        *cur = tails[*tail_count].assume_init_read();
    }
}

/// Finish small aligned iodata (`<= HEAP_BIN_LIMIT` bytes) directly into the process nursery
/// without an intermediate stack buffer or second copy; spill larger/deeper/unaligned inputs
/// to `short_iolist_to_binary_medium`.
#[inline(never)]
fn short_iolist_to_binary(p: &mut Process, mut cur: Eterm) -> BifResult {
    use core::mem::MaybeUninit;

    // Leave the step that can exhaust the budget to the preemptible walker.
    let reductions = p
        .ctx
        .reds_left
        .clamp(1, (1 + INLINE_IOLIST_STEPS / ELEMS_PER_RED) as i64)
        as usize;
    let limit = INLINE_IOLIST_STEPS.min(reductions * ELEMS_PER_RED - 1);

    let top = p.ctx.heap_top();
    let limit_ptr = p.ctx.heap_limit();
    let avail_words = if top <= limit_ptr {
        (limit_ptr as usize - top as usize) / 8
    } else {
        0
    };
    if avail_words < SMALL_IOLIST_WORDS {
        return short_iolist_to_binary_medium(p, &[], &[], cur, 0, limit);
    }

    // SAFETY: `avail_words >= SMALL_IOLIST_WORDS` guarantees `top..top.add(2 + 8)` lies within
    // the nursery. We do not advance `p.ctx.heap_top` until the fast path completes cleanly.
    let dst = unsafe { top.add(2) as *mut u8 };
    let mut tails = [MaybeUninit::<Eterm>::uninit(); SMALL_IOLIST_TAILS];
    let mut tail_count = 0usize;
    let mut len = 0usize;
    let mut steps = 0usize;
    let complete = unsafe {
        walk_bounded_iolist::<{ crate::term::HEAP_BIN_LIMIT }, SMALL_IOLIST_TAILS, true>(
            dst,
            &mut tails,
            &mut tail_count,
            &mut len,
            &mut steps,
            &mut cur,
            limit,
        )
    };
    if complete {
        if steps >= ELEMS_PER_RED {
            charge(p, (steps / ELEMS_PER_RED) as i64);
        }
        let term = unsafe {
            let (term, total_words) = crate::binary::commit_heap_binary(top, len);
            p.ctx.set_heap_top(top.add(total_words));
            term
        };
        return Ok(term);
    }

    let prefix = unsafe { core::slice::from_raw_parts(dst, len) };
    let pending = unsafe { core::slice::from_raw_parts(tails.as_ptr().cast(), tail_count) };
    short_iolist_to_binary_medium(p, prefix, pending, cur, steps, limit)
}

#[inline(never)]
fn short_iolist_to_binary_medium(
    p: &mut Process,
    init_prefix: &[u8],
    init_tails: &[Eterm],
    mut cur: Eterm,
    mut steps: usize,
    limit: usize,
) -> BifResult {
    use core::mem::MaybeUninit;

    let mut tails = [MaybeUninit::<Eterm>::uninit(); INLINE_IOLIST_TAILS];
    let mut tail_count = init_tails.len();
    if tail_count > 0 {
        unsafe {
            core::ptr::copy_nonoverlapping(
                init_tails.as_ptr(),
                tails.as_mut_ptr().cast(),
                tail_count,
            );
        }
    }
    let mut prefix = [MaybeUninit::<u8>::uninit(); INLINE_IOLIST_BYTES];
    let mut len = init_prefix.len();
    if len > 0 {
        unsafe {
            core::ptr::copy_nonoverlapping(init_prefix.as_ptr(), prefix.as_mut_ptr().cast(), len);
        }
    }
    let complete = unsafe {
        walk_bounded_iolist::<INLINE_IOLIST_BYTES, INLINE_IOLIST_TAILS, true>(
            prefix.as_mut_ptr().cast(),
            &mut tails,
            &mut tail_count,
            &mut len,
            &mut steps,
            &mut cur,
            limit,
        )
    };
    charge(p, (steps / ELEMS_PER_RED) as i64);
    // The walker wrote every byte in 0..len and every live tail in 0..tail_count.
    let prefix = unsafe { core::slice::from_raw_parts(prefix.as_ptr().cast(), len) };
    if complete {
        return Ok(heap::make_binary(p, prefix));
    }

    let mut out = IoBuffer::new();
    out.extend(prefix);
    let mut stack = IoBuffer::new();
    stack.extend(unsafe { core::slice::from_raw_parts(tails.as_ptr().cast(), tail_count) });
    let state = IoState::new(out, stack, crate::bulk::OUTPUT_SIZING);
    continue_iolist(p, state, cur, steps % ELEMS_PER_RED, false)
}

fn iolist_to_output(p: &mut Process, data: Eterm, iovec: bool) -> BifResult {
    if data.is_binary() {
        return Ok(if !iovec {
            data
        } else if crate::binary::byte_size(data) == 0 {
            Eterm::NIL
        } else {
            heap::make_list(p, &[data])
        });
    }
    if !iovec && p.trap.is_none() && p.ctx.reds_left > 0 {
        return short_iolist_to_binary(p, data);
    }
    let mut st = take_trap::<IoState>(p, BIF_IOLIST)
        .map(|b| *b)
        .unwrap_or_else(|| {
            let mut stack = IoBuffer::new();
            stack.push(data);
            IoState::new(IoBuffer::new(), stack, crate::bulk::OUTPUT_SIZING)
        });
    let cur = st.stack.pop().unwrap_or(Eterm::NIL);
    continue_iolist(p, st, cur, 0, iovec)
}

fn continue_iolist(
    p: &mut Process,
    mut st: IoState,
    mut cur: Eterm,
    mut steps: usize,
    iovec: bool,
) -> BifResult {
    if matches!(st.presize, Presize::Measuring(_)) && !st.presize(p, cur, iovec)? {
        st.stack.push(cur);
        return Err(set_trap(p, BIF_IOLIST, st));
    }
    loop {
        while !cur.is_nil() {
            cur = if cur.is_cons() {
                let head = cur.head();
                let tail = cur.tail();
                if let Some(byte) = head.as_small() {
                    st.out.push(u8::try_from(byte).map_err(|_| Exc::badarg())?);
                    tail
                } else if head.is_nil() {
                    tail
                } else if head.is_cons() {
                    if !tail.is_nil() {
                        st.stack.push(tail);
                    }
                    head
                } else {
                    crate::binary::iolist_bytes(head).ok_or_else(Exc::badarg)?;
                    if !tail.is_nil() {
                        st.stack.push(tail);
                    }
                    if budget_chunk(p, &mut steps) {
                        st.stack.push(head);
                        return Err(set_trap(p, BIF_IOLIST, st));
                    }
                    cur = head;
                    continue;
                }
            } else {
                let (bytes, shift) = crate::binary::iolist_bytes(cur).ok_or_else(Exc::badarg)?;
                if st.append_binary(p, cur, bytes, shift, iovec) {
                    charge(p, 1);
                    if p.ctx.reds_left <= 0
                        || (st.needs_presize() && !st.presize(p, cur, iovec)?)
                    {
                        st.stack.push(cur);
                        return Err(set_trap(p, BIF_IOLIST, st));
                    }
                    continue;
                }
                Eterm::NIL
            };
            if st.needs_presize() && !st.presize(p, cur, iovec)? {
                st.stack.push(cur);
                return Err(set_trap(p, BIF_IOLIST, st));
            }
            if budget_chunk(p, &mut steps) && (!cur.is_nil() || !st.stack.is_empty()) {
                if !cur.is_nil() {
                    st.stack.push(cur);
                }
                return Err(set_trap(p, BIF_IOLIST, st));
            }
        }
        let Some(next) = st.stack.pop() else {
            break;
        };
        cur = next;
    }
    if iovec {
        st.flush(p);
        Ok(st.segments.finish(Eterm::NIL))
    } else {
        Ok(st.take_binary(p))
    }
}
fn b_binary_part(p: &mut Process, a: &[Eterm]) -> BifResult {
    let (b, start, len) = if a.len() == 2 {
        if !a[1].is_tuple() || a[1].tuple_elems().len() != 2 {
            return Err(Exc::badarg());
        }
        (a[0], a[1].tuple_elems()[0], a[1].tuple_elems()[1])
    } else {
        (a[0], a[1], a[2])
    };
    if !b.is_binary() {
        return Err(Exc::badarg());
    }
    let s = start.as_small().ok_or_else(Exc::badarg)?;
    let l = len.as_small().ok_or_else(Exc::badarg)?;
    let size = crate::binary::byte_size(b) as i64;
    let (from, to) = if l >= 0 { (s, s + l) } else { (s + l, s) };
    if from < 0 || to > size {
        return Err(Exc::badarg());
    }
    let (orig, off) = crate::binary::unwrap_root(b);
    Ok(heap::make_sub_binary(
        p,
        orig,
        off + from as u64 * 8,
        (to - from) as u64 * 8,
    ))
}
fn b_split_binary(p: &mut Process, a: &[Eterm]) -> BifResult {
    let n = as_usize(a[1])? as u64;
    // A bitstring splits after a whole number of bytes; the bits left over go to the second part.
    if !a[0].is_bitstring() || n > crate::binary::bit_size(a[0]) / 8 {
        return Err(Exc::badarg());
    }
    let rest = crate::binary::bit_size(a[0]) - n * 8;
    let (root, off) = crate::binary::unwrap_root(a[0]);
    let l = heap::make_sub_binary(p, root, off, n * 8);
    let r = heap::make_sub_binary(p, root, off + n * 8, rest);
    Ok(heap::make_tuple(p, &[l, r]))
}

// ---- maps ----
fn badmap(p: &mut Process, m: Eterm) -> Exc {
    Exc::error2(p, Eterm::from_atom(abi::ATOM_BADMAP), m)
}
fn b_map_size(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_map() {
        return Err(badmap(p, a[0]));
    }
    Ok(Eterm::small(map::size(a[0]) as i64))
}
fn b_maps_get(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[1].is_map() {
        return Err(badmap(p, a[1]));
    }
    match map::find(p, a[1], a[0])? {
        Some(v) => Ok(v),
        None if a.len() == 3 => Ok(a[2]),
        None => Err(Exc::error2(p, Eterm::from_atom(abi::ATOM_BADKEY), a[0])),
    }
}
fn b_map_get(p: &mut Process, a: &[Eterm]) -> BifResult {
    b_maps_get(p, a)
}
fn b_maps_find(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[1].is_map() {
        return Err(badmap(p, a[1]));
    }
    match map::find(p, a[1], a[0])? {
        Some(v) => Ok(heap::make_tuple(p, &[Eterm::OK, v])),
        None => Ok(crate::atom!("error")),
    }
}
fn b_is_map_key(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[1].is_map() {
        return Err(badmap(p, a[1]));
    }
    Ok(Eterm::from_bool(map::find(p, a[1], a[0])?.is_some()))
}
fn b_maps_put(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[2].is_map() {
        return Err(badmap(p, a[2]));
    }
    map::update(p, a[2], a[0], a[1], false).map(|map| map.unwrap_or(a[2]))
}
fn b_maps_update(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[2].is_map() {
        return Err(badmap(p, a[2]));
    }
    // One walk: an absent key fails before anything is allocated.
    map::update(p, a[2], a[0], a[1], true)?.ok_or_else(|| Exc::error2(p, Eterm::from_atom(abi::ATOM_BADKEY), a[0]))
}
fn b_maps_remove(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[1].is_map() {
        return Err(badmap(p, a[1]));
    }
    Ok(map::take(p, a[1], a[0])?.map_or(a[1], |(_, map)| map))
}
fn b_maps_take(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[1].is_map() {
        return Err(badmap(p, a[1]));
    }
    match map::take(p, a[1], a[0])? {
        Some((v, m)) => Ok(heap::make_tuple(p, &[v, m])),
        None => Ok(crate::atom!("error")),
    }
}
enum MapListItem {
    Key,
    Value,
    Pair,
}

struct MapListState {
    cursor: map::Entries,
    iterator: Eterm,
    list: heap::ListBuilder,
}

fn map_list(p: &mut Process, input: Eterm, item: MapListItem) -> BifResult {
    let mut state = take_trap::<MapListState>(p, BIF_MAP_LIST)
        .map(|state| *state)
        .unwrap_or_else(|| MapListState {
            cursor: map::Entries::new(input),
            iterator: if input.is_map() {
                crate::atom!("none")
            } else {
                input
            },
            list: heap::ListBuilder::new(),
        });
    let mut steps = 0;
    while let Some((key, value)) = state.cursor.next() {
        let elem = match item {
            MapListItem::Key => key,
            MapListItem::Value => value,
            MapListItem::Pair => heap::make_tuple(p, &[key, value]),
        };
        state.list.push(p, elem);
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_MAP_LIST, state));
        }
    }
    while state.iterator != crate::atom!("none") {
        let next = state.iterator;
        if next.is_cons() {
            let args = [next.head(), next.tail(), crate::atom!("iterator")];
            state.iterator = match bif_ext::erts_internal_map_next(p, &args) {
                Ok(iterator) => iterator,
                Err(e) if e.is_trap() => return Err(set_trap(p, BIF_MAP_LIST, state)),
                Err(_) => return Err(badmap(p, input)),
            };
        } else if next.is_tuple() {
            let &[key, value, tail] = next.tuple_elems() else {
                return Err(badmap(p, input));
            };
            let pair = heap::make_tuple(p, &[key, value]);
            state.list.push(p, pair);
            state.iterator = tail;
        } else {
            return Err(badmap(p, input));
        }
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_MAP_LIST, state));
        }
    }
    Ok(state.list.finish(Eterm::NIL))
}

fn b_maps_keys(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_map() {
        return Err(badmap(p, a[0]));
    }
    map_list(p, a[0], MapListItem::Key)
}

fn b_maps_values(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_map() {
        return Err(badmap(p, a[0]));
    }
    map_list(p, a[0], MapListItem::Value)
}

fn b_maps_to_list(p: &mut Process, a: &[Eterm]) -> BifResult {
    map_list(p, a[0], MapListItem::Pair)
}

/// The map of the keys in the list `keys`, all with `value`.
pub(crate) fn map_of_keys(p: &mut Process, keys: Eterm, value: Eterm) -> BifResult {
    build_map(p, MapInput::Keys(keys, value))
}

fn build_map(p: &mut Process, source: MapInput) -> BifResult {
    let mut building = take_trap::<map::Building>(p, BIF_MAP_BUILD).map_or_else(|| map::Building::new(source), |building| *building);
    match building.go_on(p)? {
        Some(map) => Ok(map),
        None => Err(set_trap(p, BIF_MAP_BUILD, building)),
    }
}

fn b_maps_from_list(p: &mut Process, a: &[Eterm]) -> BifResult {
    if p.trap.is_none() {
        let mut cur = a[0];
        let mut data = [(Eterm::NIL, Eterm::NIL); map::FLAT_MAX];
        let mut len = 0;
        while cur.is_cons() && len < data.len() {
            let item = cur.head();
            if !item.is_tuple() || item.header() != term::TUPLE_2_HEADER {
                return Err(Exc::badarg());
            }
            data[len] = (item.word_term(0), item.word_term(1));
            len += 1;
            cur = cur.tail();
        }
        if cur.is_nil() {
            if let Some(map) = map::flat_from_pairs(p, &mut Glance::new(), &data[..len]) {
                return Ok(map);
            }
        }
    }
    build_map(p, MapInput::List(a[0]))
}
fn b_maps_new(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(map::empty(p))
}
fn b_maps_merge(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_map() {
        return Err(badmap(p, a[0]));
    }
    if !a[1].is_map() {
        return Err(badmap(p, a[1]));
    }
    if map::size(a[1]) == 0 {
        return Ok(a[0]);
    }
    if map::size(a[0]) == 0 {
        return Ok(a[1]);
    }
    if let (true, Some((left_keys, left_values)), Some((right_keys, right_values))) =
        (p.trap.is_none() && map::size(a[0]).max(map::size(a[1])) <= map::FLAT_MAX, map::flat_parts(a[0]), map::flat_parts(a[1]))
    {
        if map::has_ordered_flat_parts(a[0]) && map::has_ordered_flat_parts(a[1]) {
            if let Some(merged) = map::merge_ordered_flat(p, left_keys, left_values, right_keys, right_values) {
                return Ok(merged);
            }
        } else {
            let len = left_keys.len() + right_keys.len();
            if len <= map::FLAT_MAX {
                let mut pairs = [core::mem::MaybeUninit::<(Eterm, Eterm)>::uninit(); map::FLAT_MAX];
                let entries = left_keys
                    .iter()
                    .zip(left_values)
                    .chain(right_keys.iter().zip(right_values));
                for (pair, (&key, &value)) in pairs.iter_mut().zip(entries) {
                    pair.write((Eterm(key), Eterm(value)));
                }
                // SAFETY: `entries` has length `len` and initialized `pairs[..len]`.
                let slice = unsafe { core::slice::from_raw_parts(pairs.as_ptr().cast(), len) };
                if let Some(merged) = map::flat_from_pairs(p, &mut Glance::new(), slice) {
                    return Ok(merged);
                }
            }
        }
    }
    build_map(
        p,
        MapInput::Merge(Box::new([map::Entries::new(a[0]), map::Entries::new(a[1])])),
    )
}

// ---- native records ----
fn record_err(p: &mut Process, rec: Eterm, e: record::RecordError) -> Exc {
    match e {
        record::RecordError::BadRecord => {
            Exc::error2(p, Eterm::from_atom(abi::ATOM_BADRECORD), rec)
        }
        record::RecordError::BadField(f) => {
            let mn = heap::make_tuple(p, &[record::module(rec), record::name(rec)]);
            let inner = heap::make_tuple(p, &[mn, f]);
            Exc::error2(p, crate::atom!("badfield"), inner)
        }
    }
}
// The `records` BIFs follow `erts/emulator/beam/erl_record.c` (OTP 29.1.2) case by case:
// `get/2`, `get_module/1` and `get_name/1` raise `badarg`, `get_field_names/1` and
// `is_exported/1` raise `{badrecord, Arg}` on a non-record.
fn b_records_get(_: &mut Process, a: &[Eterm]) -> BifResult {
    let (key, rec) = (a[0], a[1]);
    if !rec.is_record() {
        return Err(Exc::badarg());
    }
    record::field_index(rec, key)
        .map(|i| record::value(rec, i))
        .ok_or_else(Exc::badarg)
}
fn b_records_get_module(_: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_record() {
        return Err(Exc::badarg());
    }
    Ok(record::module(a[0]))
}
fn b_records_get_name(_: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_record() {
        return Err(Exc::badarg());
    }
    Ok(record::name(a[0]))
}
fn b_records_is_exported(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_record() {
        return Err(record_err(p, a[0], record::RecordError::BadRecord));
    }
    Ok(Eterm::from_bool(record::exported(a[0])))
}
fn b_records_get_field_names(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_record() {
        return Err(record_err(p, a[0], record::RecordError::BadRecord));
    }
    list_of(p, record::names(a[0]))
}
/// `records:update(Rec, Module, Name, #{Field => Value})`; `Name = '_'` skips the
/// module/name check, a mismatch raises `{badrecord, Name}`.
fn b_records_update(p: &mut Process, a: &[Eterm]) -> BifResult {
    let (rec, module, name, ups) = (a[0], a[1], a[2], a[3]);
    if !rec.is_record() {
        return Err(record_err(p, rec, record::RecordError::BadRecord));
    }
    // Module and name atoms are compared with the record's (non-atoms never match).
    if name != crate::atom!("_") && (record::module(rec) != module || record::name(rec) != name) {
        return Err(Exc::error2(p, Eterm::from_atom(abi::ATOM_BADRECORD), name));
    }
    if !ups.is_map() {
        return Err(badmap(p, ups));
    }
    if map::size(ups) == 0 {
        return Ok(rec);
    }
    record::update_in_turns(p, rec, record::Updates::Map(ups))?.map_err(|e| record_err(p, rec, e))
}
/// `records:create(Module, Name, [{Field, Value}], #{is_exported => Bool})`: builds a
/// record from the given fields alone (no definition needed), fields in list order.
fn b_records_create(p: &mut Process, a: &[Eterm]) -> BifResult {
    let (module, name, fs, opts) = (a[0], a[1], a[2], a[3]);
    if !module.is_atom() || !name.is_atom() {
        return Err(Exc::error2(p, Eterm::from_atom(abi::ATOM_BADRECORD), name));
    }
    if !opts.is_map() {
        return Err(badmap(p, opts));
    }
    if map::size(opts) != 1 {
        return Err(Exc::badarg());
    }
    let exported = match map::get(opts, crate::atom!("is_exported")) {
        Some(v) if v == Eterm::TRUE => true,
        Some(v) if v == Eterm::FALSE => false,
        _ => return Err(Exc::badarg()),
    };
    if let Some(copy) = take_trap::<RecordCopy>(p, BIF_RECORD_COPY) {
        return copy.finish(p);
    }
    let fields = fold_options(p, fs, RecordFields::default(), |fields, pair, _| {
        // What is wrong first is told, but only once the list is known to be proper.
        if fields.wrong.is_some() {
            return Ok(());
        }
        match *if pair.is_tuple() { pair.tuple_elems() } else { &[] } {
            [key, value] if key.is_atom() => {
                fields.twice |= !fields.seen.insert(key.atom_id());
                fields.keys.push(key);
                fields.values.push(value);
            }
            [key, _] => fields.wrong = Some(Some(key)),
            _ => fields.wrong = Some(None),
        }
        Ok(())
    })?;
    match fields.wrong {
        None => {}
        Some(None) => return Err(Exc::badarg()),
        Some(Some(key)) => {
            let mn = heap::make_tuple(p, &[module, name]);
            let inner = heap::make_tuple(p, &[mn, key]);
            return Err(Exc::error2(p, crate::atom!("badfield"), inner));
        }
    }
    // Duplicates are rejected only after every key passed the atom check.
    if fields.twice {
        return Err(Exc::badarg());
    }
    if !crate::scope::has_room(fields.keys.len().saturating_mul(16)) {
        return Err(Exc::system_limit());
    }
    let record = record::begin(p, module, name, exported, fields.keys.len());
    RecordCopy { fields, copied: 0, record }.finish(p)
}

/// The fields for a record, as they are read from a list.
#[derive(Default)]
struct RecordFields {
    seen: std::collections::BTreeSet<u32>,
    keys: Vec<Eterm>,
    values: Vec<Eterm>,
    twice: bool,
    /// The first that is none: its key, if it has one.
    wrong: Option<Option<Eterm>>,
}

impl Fold for RecordFields {
    const ID: usize = BIF_RECORD_FIELDS;
}

struct RecordCopy {
    fields: RecordFields,
    copied: usize,
    record: heap::TupleBuilder,
}

impl RecordCopy {
    fn finish(mut self, p: &mut Process) -> BifResult {
        let RecordFields { keys, values, .. } = &self.fields;
        while self.record.remaining() != 0 {
            let (from, at) = match self.copied.checked_sub(keys.len()) {
                None => (keys, self.copied),
                Some(at) => (values, at),
            };
            let some = &from[at..from.len().min(at + ELEMS_PER_RED)];
            self.record.extend(some);
            self.copied += some.len();
            if some.len() == ELEMS_PER_RED {
                charge(p, 1);
                if p.ctx.reds_left <= 0 {
                    return Err(set_trap(p, BIF_RECORD_COPY, self));
                }
            }
        }
        Ok(self.record.finish())
    }
}

// ---- processes ----
fn b_self(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(p.pid())
}
fn b_node0(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(term::local_node())
}
fn b_node1(_: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0].is_pid() || a[0].is_port() || a[0].is_ref() {
        return Ok(term::node_of(a[0]));
    }
    Err(Exc::badarg())
}
fn b_make_ref(p: &mut Process, _: &[Eterm]) -> BifResult {
    let id = scheduler::new_ref_id();
    Ok(heap::make_ref(p, id, 0))
}
fn b_link(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_pid() && !a[0].is_port() {
        return Err(Exc::badarg());
    }
    let target = a[0];
    let priority = optional_priority(p, a, 1)?;
    if !p.trap_exit
        && ((target.is_local_pid() && !scheduler::is_alive(target))
            || (target.is_local_port() && !crate::port::is_open(target)))
    {
        crate::scope::refuse_foreign(target)?;
        return Err(Exc::error(crate::atom!("noproc")));
    }
    match scheduler::link_with_priority(p, target, priority) {
        true => Ok(Eterm::TRUE),
        false => Err(Exc::badarg()),
    }
}

fn optional_priority(p: &mut Process, args: &[Eterm], index: usize) -> Result<bool, Exc> {
    let options = args.get(index).copied().unwrap_or(Eterm::NIL);
    let [priority] = option_flags(p, options, [crate::atom!("priority")])?;
    Ok(priority)
}
fn b_unlink(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_pid() && !a[0].is_local_port() {
        return Err(Exc::badarg());
    }
    scheduler::unlink(p, a[0]);
    Ok(Eterm::TRUE)
}
fn b_monitor(p: &mut Process, a: &[Eterm]) -> BifResult {
    if a[0] == crate::atom!("time_offset") && a[1] == crate::atom!("clock_service") {
        return Ok(scheduler::monitor_time_offset(p, None, false));
    }
    match a {
        [kind, target]
            if *kind == crate::atom!("process") && scheduler::is_process_monitor_target(*target) => {}
        [kind, target] if *kind == crate::atom!("port") && target.is_local_port() => {}
        _ => return Err(Exc::badarg()),
    }
    Ok(scheduler::monitor(p, a[1]))
}
/// A `demonitor` that has only the messages left to go through; so far there was no `'DOWN'`.
struct Flushing {
    answer: Eterm,
    /// How many are left of the priority messages, and of the others, that were there when the monitor went.
    left: [usize; 2],
}

/// `erlang:demonitor/1,2`. With `info` the answer is whether the monitor was still there. The monitor goes in the
/// first turn. With `flush`, the messages there are at that moment are gone through in as many turns as that takes,
/// and none that comes later: a `'DOWN'` still on its way finds no monitor, and is dropped (`handle_signal`).
///
/// OTP 29.1.2 has a `receive {_, Ref, _, _, _} -> .. after 0 -> .. end` there
/// (`erts_internal:flush_monitor_messages/3`), which looks at what comes meanwhile too. The runtime sends none that it
/// could find; it would take a message of that form that a process has made itself, which here stays in the mailbox.
fn b_demonitor(p: &mut Process, a: &[Eterm]) -> BifResult {
    let monitor = a[0];
    if !monitor.is_ref() || term::node_of(monitor) != term::local_node() {
        return Err(Exc::badarg());
    }
    let mut flushing = match take_trap::<Flushing>(p, BIF_FLUSH) {
        Some(flushing) => *flushing,
        None => {
            let options = a.get(1).copied().unwrap_or(Eterm::NIL);
            let [flush, info] = option_flags(p, options, [crate::atom!("flush"), crate::atom!("info")])?;
            let outcome = scheduler::demonitor_checked(p, monitor);
            let answer = Eterm::from_bool(!info || outcome != scheduler::DemonitorOutcome::NotFound);
            if !flush || outcome == scheduler::DemonitorOutcome::RemovedLivePort || !monitor.is_local_ref() {
                return Ok(answer);
            }
            let priority = p.mbox.prio_len();
            Flushing { answer, left: [priority, p.mbox.len() - priority] }
        }
    };
    // Drop a pending DOWN for this monitor.
    let rid = monitor.word(0);
    let is_down = |m: Eterm| {
        m.is_tuple() && m.tuple_elems().len() == 5 && m.tuple_elems()[1].is_local_ref() && m.tuple_elems()[1].word(0) == rid
    };
    'lanes: for lane in 0..2 {
        while flushing.left[lane] != 0 {
            let some = flushing.left[lane].min(ELEMS_PER_RED);
            if p.mbox.seek_in(lane == 0, some, is_down) {
                scheduler::recv_remove(p);
                break 'lanes;
            }
            flushing.left[lane] -= some;
            charge(p, (some / ELEMS_PER_RED) as i64);
            if some == ELEMS_PER_RED && p.ctx.reds_left <= 0 {
                return Err(set_trap(p, BIF_FLUSH, flushing));
            }
        }
    }
    p.mbox.reset();
    Ok(flushing.answer)
}

fn b_exit1(_: &mut Process, a: &[Eterm]) -> BifResult {
    Err(Exc::exit(a[0]))
}
fn b_exit2(p: &mut Process, args: &[Eterm]) -> BifResult {
    exit_signal(p, args, true)
}

fn b_exit_signal(p: &mut Process, args: &[Eterm]) -> BifResult {
    exit_signal(p, args, false)
}

fn exit_signal(p: &mut Process, args: &[Eterm], legacy: bool) -> BifResult {
    let (target, reason) = (args[0], args[1]);
    if !target.is_pid() && !target.is_local_port() && !target.is_ref() {
        return Err(Exc::badarg());
    }
    let priority = optional_priority(p, args, 2)?;
    if !scheduler::send_exit_signal(p.pid(), target, reason, priority, legacy) {
        return Err(Exc::badarg());
    }
    if legacy && target == p.pid() && (!p.trap_exit || reason == Eterm::KILL) {
        scheduler::fetch_signals(p);
        #[cfg(not(target_arch = "wasm32"))]
        scheduler::die_now(p);
        #[cfg(target_arch = "wasm32")]
        {
            scheduler::mark_exit(p);
            return Err(Exc { class: EXC_KILL, reason: Eterm::NIL });
        }
    }
    Ok(Eterm::TRUE)
}
/// `erlang:error/1,2,3`. What the options say for the trace is found out here, in turns;
/// `attach_bif_stacktrace` puts it there, with the arguments given.
fn b_error(p: &mut Process, a: &[Eterm]) -> BifResult {
    if let Some(&options) = a.get(2) {
        // As OTP 29.1.2 reads them (`error_3`, `erts/emulator/beam/bif.c`): the last
        // `{error_info, Map}`, and none at all if there is any other element.
        let (ErrorInfo(info), end) = fold_list(p, options, ErrorInfo(None), |info, option, rest| {
            match if option.is_tuple() { option.tuple_elems() } else { &[] } {
                &[key, map] if key == crate::atom!("error_info") && map.is_map() => info.0 = Some(map),
                _ => (info.0, *rest) = (None, Eterm::NIL),
            }
            Ok(())
        })?;
        p.failure = info.filter(|_| end.is_nil()).map(crate::process::Failure::Info);
    }
    Err(Exc::error(a[0]))
}

/// The map of the last `{error_info, Map}` among the options of `erlang:error/3`.
struct ErrorInfo(Option<Eterm>);

impl Fold for ErrorInfo {
    const ID: usize = BIF_ERROR_INFO;
}

fn b_throw(_: &mut Process, a: &[Eterm]) -> BifResult {
    Err(Exc::throw(a[0]))
}
by_item! {
/// `process_flag/2`. [`b_process_flag_of`] is what is left to set of another process.
fn b_process_flag(p, a), PROCESS_FLAGS: a[0];
    "async_dist" => any Ok(Eterm::from_bool(std::mem::replace(&mut p.async_dist, bool_arg(a[1])?))),
    "sensitive" => any Ok(Eterm::from_bool(std::mem::replace(&mut p.sensitive, bool_arg(a[1])?))),
    "error_handler" => any {
        if !a[1].is_atom() {
            return Err(Exc::badarg());
        }
        Ok(std::mem::replace(&mut p.error_handler, a[1]))
    },
    "trap_exit" => any Ok(Eterm::from_bool(std::mem::replace(&mut p.trap_exit, bool_arg(a[1])?))),
    "message_queue_data" => any {
        let data = crate::mailbox::MessageQueueData::from_atom(a[1]).ok_or_else(Exc::badarg)?;
        Ok(p.mbox.set_data(data).atom())
    },
    "priority" => any {
        let pr = crate::process::Priority::from_atom(a[1]).ok_or_else(Exc::badarg)?;
        Ok(p.set_priority(pr).atom())
    },
    "fullsweep_after" => any {
        let n = a[1].as_small().filter(|n| *n >= 0).ok_or_else(Exc::badarg)?;
        let old = std::mem::replace(&mut p.heap.fullsweep_after, u32::try_from(n).unwrap_or(u32::MAX));
        Ok(heap::make_uint(p, u64::from(old)))
    },
    "max_heap_size" => any {
        crate::max_heap::process_flag(p, a[1])
    },
    "min_heap_size" => any {
        let n = as_usize(a[1])?;
        let new_min = crate::process::min_heap_floor(n).ok_or_else(Exc::badarg)?;
        if !crate::scope::has_room(8 * new_min) {
            return Err(Exc::system_limit());
        }
        if p.max_heap.size() != 0 && new_min > p.max_heap.size() {
            return Err(Exc::badarg());
        }
        let old = std::mem::replace(&mut p.heap.min_heap, new_min);
        if p.heap.young_target < new_min {
            p.heap.young_target = new_min;
        }
        Ok(heap::make_uint(p, old as u64))
    },
    "min_bin_vheap_size" => any {
        let min = crate::process::binary_heap_floor(as_usize(a[1])?);
        let old = p.heap.set_binary_heap_floor(min);
        if p.heap.binary_gc_due() {
            p.ctx.set_heap_limit(p.ctx.heap_top());
        }
        Ok(heap::make_uint(p, old as u64))
    },
    "save_calls" => root save_calls(p, a[1]),
    "monitor_nodes" => root crate::dist::control::monitor_nodes(p, a[1], Eterm::NIL),
    _ => match *flag_or_item(a[0]) {
        [flag, options] => process_flag_with(p, &[flag, options, a[1]]),
        _ => Err(Exc::badarg()),
    },
}

by_item! {
/// `process_flag({Flag, Options}, Value)`, given `Flag`, `Options` and `Value`.
fn process_flag_with(p, a), PROCESS_FLAGS_WITH: a[0];
    "monitor_nodes" => root crate::dist::control::monitor_nodes(p, a[2], a[1]),
    _ => Err(Exc::badarg()),
}

by_item! {
/// `erts_internal:process_flag(Pid, Flag, Value)`.
fn b_process_flag_of(p, a), PROCESS_FLAGS_OF: a[1];
    "save_calls" => root crate::process_request::process_flag(p, a),
    // It says what is wrong with the pid, before the flag.
    _ => crate::process_request::process_flag(p, a),
}

/// The elements of a flag or an item with options.
fn flag_or_item(t: Eterm) -> &'static [Eterm] {
    if t.is_tuple() { t.tuple_elems() } else { &[] }
}

/// What a process may set of another one: `save_calls`.
pub(crate) fn process_flag_shared(p: &mut Process, flag: Eterm, value: Eterm) -> BifResult {
    if flag != crate::atom!("save_calls") {
        return Err(Exc::badarg());
    }
    save_calls(p, value)
}

fn save_calls(p: &mut Process, value: Eterm) -> BifResult {
    let size = value
        .as_small()
        .filter(|&value| (0..=10_000).contains(&value))
        .ok_or_else(Exc::badarg)? as usize;
    let buffer = (size > 0).then(|| {
        Box::new(crate::process::CallHistory {
            size,
            calls: std::collections::VecDeque::with_capacity(size),
        })
    });
    let old = std::mem::replace(&mut p.call_history, buffer);
    if old.is_none() == (size > 0) {
        p.ctx.reds_left = 0;
    }
    Ok(Eterm::small(old.map_or(0, |history| history.size) as i64))
}
fn b_register(p: &mut Process, a: &[Eterm]) -> BifResult {
    let _ = p;
    if scheduler::register_name(a[0], a[1]) {
        Ok(Eterm::TRUE)
    } else {
        Err(Exc::badarg())
    }
}
fn b_unregister(_: &mut Process, a: &[Eterm]) -> BifResult {
    if scheduler::unregister_name(a[0]) {
        Ok(Eterm::TRUE)
    } else {
        Err(Exc::badarg())
    }
}
/// `erlang:whereis/1`: `badarg` for a name that is not an atom, as in OTP 29 (`whereis_1`,
/// `erts/emulator/beam/register.c`). The registry is keyed by atom index, so another term must
/// not be looked up by its bits.
fn b_whereis(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_atom() {
        return Err(Exc::badarg());
    }
    Ok(p.scope.named(a[0].atom_id()).unwrap_or(Eterm::UNDEFINED))
}
fn b_registered(p: &mut Process, _: &[Eterm]) -> BifResult {
    let r = scheduler::registered();
    Ok(heap::make_list(p, &r))
}
fn b_processes(p: &mut Process, _: &[Eterm]) -> BifResult {
    let pids: Vec<Eterm> = p.scope
        .pids()
        .into_iter()
        .map(Eterm::from_pid)
        .collect();
    Ok(heap::make_list(p, &pids))
}
fn b_send(p: &mut Process, a: &[Eterm]) -> BifResult {
    if let [dest, msg] = *a {
        scheduler::send_compiled(p, dest, msg)?;
        return Ok(msg);
    }
    let sent = if let Some(sent) = scheduler::resume_send(p, a[0], a[1]) {
        sent?
    } else {
        let [priority, nosuspend, noconnect] = option_flags(
            p,
            a[2],
            [crate::atom!("priority"), crate::atom!("nosuspend"), crate::atom!("noconnect")],
        )?;
        let options = scheduler::SendOptions { priority, nosuspend, connect: !noconnect };
        scheduler::send_with_options(p, a[0], a[1], options)?
    };
    Ok(match sent {
        scheduler::Sent::Yes => Eterm::OK,
        scheduler::Sent::Busy => crate::atom!("nosuspend"),
        scheduler::Sent::NoConnect => crate::atom!("noconnect"),
    })
}
/// What the options of `erlang:alias/1` say: of `reply` and `explicit_unalias`, the last one holds.
struct AliasOptions {
    priority: bool,
    reply: bool,
}

impl Fold for AliasOptions {
    const ID: usize = BIF_ALIAS_OPTIONS;
}

/// `erlang:alias/0,1`.
fn b_alias(p: &mut Process, a: &[Eterm]) -> BifResult {
    let options = a.first().copied().unwrap_or(Eterm::NIL);
    let none = AliasOptions { priority: false, reply: false };
    // (By its name, which is there: `atom!` would add its own to the table when it is first asked for.)
    let read = |known: &mut AliasOptions, option: Eterm| {
        match crate::nif::heap::atom_text(option.0) {
            Some("priority") => known.priority = true,
            Some("reply") => known.reply = true,
            Some("explicit_unalias") => known.reply = false,
            _ => return Err(BadArg),
        }
        Ok(())
    };
    read_then_act(p, options, none, read, |p, known| Ok(scheduler::alias(p, known.priority, known.reply)))
}
fn b_unalias(p: &mut Process, a: &[Eterm]) -> BifResult {
    if !a[0].is_ref() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::from_bool(scheduler::unalias(p, a[0])))
}
fn timer_dest(a: Eterm) -> Result<Eterm, Exc> {
    if a.is_local_pid() || a.is_atom() {
        Ok(a)
    } else {
        Err(Exc::badarg())
    }
}
pub(crate) fn b_send_after(p: &mut Process, a: &[Eterm]) -> BifResult {
    let ms = a[0]
        .as_small()
        .and_then(|ms| u64::try_from(ms).ok())
        .ok_or_else(Exc::badarg)?;
    let dest = timer_dest(a[1])?;
    let tref = scheduler::send_after(ms, dest, OwnedTerm::copy_of(a[2]));
    Ok(heap::make_ref(p, tref, 0))
}
pub(crate) fn b_start_timer(p: &mut Process, a: &[Eterm]) -> BifResult {
    let ms = a[0]
        .as_small()
        .and_then(|ms| u64::try_from(ms).ok())
        .ok_or_else(Exc::badarg)?;
    let dest = timer_dest(a[1])?;
    let tref = scheduler::new_ref_id();
    // {timeout, TRef, Msg}: the ref must be known before scheduling.
    let msg = OwnedTerm::build(|f| {
        let r = heap::make_ref(f, tref, 0);
        let m = heap::copy_term(a[2], f);
        heap::make_tuple(f, &[crate::atom!("timeout"), r, m])
    });
    scheduler::send_after_with_id(tref, ms, dest, msg);
    Ok(heap::make_ref(p, tref, 0))
}
/// The timer a reference names; `None` for a reference no timer of this node can have.
pub(crate) fn timer_id(r: Eterm) -> Result<Option<u64>, Exc> {
    if !r.is_ref() {
        return Err(Exc::badarg());
    }
    Ok(r.is_local_ref().then(|| r.word(0)))
}
fn b_cancel_timer(_: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(match timer_id(a[0])?.and_then(scheduler::cancel_timer) {
        Some(ms) => Eterm::small(ms as i64),
        None => Eterm::FALSE,
    })
}
fn b_read_timer(_: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(match timer_id(a[0])?.and_then(scheduler::read_timer) {
        Some(ms) => Eterm::small(ms as i64),
        None => Eterm::FALSE,
    })
}
fn b_monotonic_time(p: &mut Process, a: &[Eterm]) -> BifResult {
    crate::bif_apps::native_time_in(p, || scheduler::runtime().start.elapsed().as_nanos() as i128, a.first().copied())
}

fn b_system_time(p: &mut Process, a: &[Eterm]) -> BifResult {
    crate::bif_apps::native_time_in(p, crate::sys::clock::system_time_ns, a.first().copied())
}
fn b_timestamp(p: &mut Process, _: &[Eterm]) -> BifResult {
    let us = (crate::sys::clock::system_time_ns().max(0) / 1000) as i64;
    Ok(heap::make_tuple(
        p,
        &heap::timestamp_parts(i128::from(us)).map(Eterm::small),
    ))
}
fn b_unique_integer(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(heap::make_int(p, scheduler::new_ref_id() as i64))
}
fn b_garbage_collect(p: &mut Process, _: &[Eterm]) -> BifResult {
    if has_collected_itself(p) {
        return Ok(Eterm::TRUE);
    }
    request_gc(p, true)
}
pub(crate) fn internal_garbage_collect(p: &mut Process, args: &[Eterm]) -> BifResult {
    if has_collected_itself(p) {
        return Ok(Eterm::TRUE);
    }
    match args[0] {
        mode if mode == crate::atom!("major") => request_gc(p, true),
        mode if mode == crate::atom!("minor") => request_gc(p, false),
        _ => Err(Exc::badarg()),
    }
}
/// Whether this call goes on after the collection it asked for: its arguments were not kept.
pub(crate) fn has_collected_itself(p: &mut Process) -> bool {
    take_trap::<()>(p, BIF_COLLECTED).is_some()
}
fn request_gc(p: &mut Process, major: bool) -> BifResult {
    if crate::gc::request_if_large(p, major) {
        return Err(set_trap(p, BIF_COLLECTED, ()));
    }
    // Adjust the limit to collect at the next safe point, with the live stack mapped.
    if major {
        p.heap.minor_since_major = p.heap.fullsweep_after;
    }
    p.ctx.set_heap_limit(p.ctx.heap_top());
    Ok(Eterm::TRUE)
}
fn b_yield(p: &mut Process, _: &[Eterm]) -> BifResult {
    // The switch comes at the next reduction check, after a message `p` may send itself first.
    scheduler::send_late_downs(p);
    p.ctx.reds_left = 0;
    Ok(Eterm::TRUE)
}
// ---- process dictionary ----

/// A large dictionary that has no room for a key more (or too much for one less, if this `erases`) is replaced
/// before the call does anything, in turns.
fn make_room(p: &mut Process, erases: bool) -> Result<(), Exc> {
    if p.dict.has_room(erases) {
        return Ok(());
    }
    take_trap::<()>(p, BIF_ROOM);
    let most = crate::scheduler::copy_budget(p);
    let mut budget = most;
    let done = p.dict.make_room(erases, &mut budget);
    crate::scheduler::charge_copy(p, most, budget);
    if !done {
        return Err(set_trap(p, BIF_ROOM, ()));
    }
    p.pending_work |= crate::process::WORK_COPY_CLEANUP;
    Ok(())
}

fn b_put(p: &mut Process, a: &[Eterm]) -> BifResult {
    match p.dict.put_in_place(a[0], a[1]) {
        Some(before) => Ok(before),
        None => put_with_room(p, a),
    }
}

#[cold]
fn put_with_room(p: &mut Process, a: &[Eterm]) -> BifResult {
    make_room(p, false)?;
    Ok(p.dict.put(a[0], a[1]).unwrap_or(Eterm::UNDEFINED))
}

fn b_get1(p: &mut Process, a: &[Eterm]) -> BifResult {
    Ok(p.dict.get(a[0]).unwrap_or(Eterm::UNDEFINED))
}

/// A list of the dictionary, as far as it is made. (While the process is inside the call nothing changes that.)
struct Entries {
    slot: usize,
    list: heap::ListBuilder,
}

/// The list of what `element` makes of the entries of the dictionary, in the order in which they are there.
fn list_entries(
    p: &mut Process,
    id: usize,
    mut element: impl FnMut(&mut Process, Eterm, Eterm) -> Option<Eterm>,
) -> BifResult {
    let begun = take_trap::<Entries>(p, id);
    let mut entries = begun.map_or(Entries { slot: 0, list: heap::ListBuilder::new() }, |entries| *entries);
    let mut steps = 0;
    while let Some(entry) = p.dict.slot(entries.slot) {
        entries.slot += 1;
        let had = p.ctx.reds_left;
        if let Some(element) = entry.and_then(|(key, value)| element(p, key, value)) {
            entries.list.push(p, element);
        }
        if budget_chunk(p, &mut steps) || had > 0 && p.ctx.reds_left <= 0 {
            return Err(set_trap(p, id, entries));
        }
    }
    Ok(entries.list.finish(Eterm::NIL))
}

fn b_get0(p: &mut Process, _: &[Eterm]) -> BifResult {
    list_entries(p, BIF_ENTRIES, |p, key, value| Some(heap::make_tuple(p, &[key, value])))
}

fn b_get_keys(p: &mut Process, _: &[Eterm]) -> BifResult {
    list_entries(p, BIF_KEYS, |_, key, _| Some(key))
}

/// `erlang:get_keys/1`: the keys whose value is `Value`.
fn b_get_keys1(p: &mut Process, a: &[Eterm]) -> BifResult {
    let wanted = a[0];
    list_entries(p, BIF_KEYS, |p, key, value| {
        if !wanted.is_immed() {
            crate::scope::charge_look(p, value);
        }
        term::eq_exact(value, wanted).then_some(key)
    })
}

fn b_erase1(p: &mut Process, a: &[Eterm]) -> BifResult {
    match p.dict.erase_in_place(a[0]) {
        Some(before) => Ok(before),
        None => erase_with_room(p, a),
    }
}

#[cold]
fn erase_with_room(p: &mut Process, a: &[Eterm]) -> BifResult {
    make_room(p, true)?;
    Ok(p.dict.erase(a[0]).unwrap_or(Eterm::UNDEFINED))
}

fn b_erase0(p: &mut Process, a: &[Eterm]) -> BifResult {
    let all = b_get0(p, a)?;
    p.dict.clear();
    Ok(all)
}

// ---- code (closed world) ----
fn b_load_binary(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(heap::make_tuple(
        p,
        &[
            Eterm::ERROR,
            Eterm::from_atom(abi::ATOM_DYNAMIC_CODE_DISABLED),
        ],
    ))
}

// ---- NIF loading (dynamic `.so` and static `.a` libraries) ----
/// Text of a path argument (charlist, binary or atom).
fn path_text(t: Eterm) -> Option<String> {
    if t.is_atom() {
        return atom::name(t.atom_id()).map(str::to_owned);
    }
    if t.is_binary() {
        return String::from_utf8(crate::binary::to_bytes(t)).ok();
    }
    let mut out = String::new();
    for c in t.list_iter() {
        out.push(char::from_u32(c.as_small()? as u32)?);
    }
    (t.proper_list_len().is_some()).then_some(out)
}

/// `erlang:load_nif(Path, LoadInfo)` for the calling module (found from the caller's
/// return address): `ok` or `{error, {Reason, Text}}` like ERTS.
fn b_load_nif(p: &mut Process, a: &[Eterm]) -> BifResult {
    let Some(path) = path_text(a[0]).filter(|_| !a[0].is_atom()) else {
        return Err(Exc::badarg());
    };
    let Some(module) = crate::program::module_at(p.ctx.saved_pc()) else {
        return Err(Exc::badarg());
    };
    let mname = atom::name(module.atom_id()).unwrap_or("").to_owned();
    let mut h = crate::nif::heap::Heap::new();
    let info = crate::nif_bridge::to_nif(a[1], &mut h);
    match crate::nif::load_nif(&mname, &path, info) {
        Ok(_) => Ok(Eterm::OK),
        Err(e) => {
            let reason = atom::atom(e.reason());
            let text = heap::make_charlist(p, &e.text());
            let inner = heap::make_tuple(p, &[reason, text]);
            Ok(heap::make_tuple(p, &[Eterm::ERROR, inner]))
        }
    }
}
/// `erlang:nif_error/1,2`: raised by NIF stubs whose library is not loaded.
fn b_nif_error(_: &mut Process, a: &[Eterm]) -> BifResult {
    Err(Exc::error(a[0]))
}

// ---- I/O & system ----
/// `erlang:display/1`: prints the term (ERTS `display` formatting) and a newline to stdout.
fn b_display(p: &mut Process, a: &[Eterm]) -> BifResult {
    let mut s = display_bytes(a[0]);
    s.push(b'\n');
    // Formatting costs per byte of text; a large term takes its share of the slice.
    charge(p, (s.len() / ELEMS_PER_RED) as i64);
    #[cfg(target_arch = "wasm32")]
    crate::sys::fd::write_stdout(&s);
    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        let _ = out.write_all(&s);
        let _ = out.flush();
    }
    Ok(Eterm::TRUE)
}
/// ERTS `erlang:display/1` text of a term (floats in `%e` notation).
/// Bytes, not text: ERTS writes the characters of a string as Latin-1 and those of an atom as UTF-8.
pub fn display_bytes(t: Eterm) -> Vec<u8> {
    let mut out = Vec::new();
    display_into(t, &mut out);
    out
}

/// ERTS `print_atom_name`: quoted unless it is a lower-case Latin-1 letter followed by Latin-1 letters,
/// digits and `_`. Reserved words are not quoted.
fn display_atom(id: u32, out: &mut Vec<u8>) {
    use std::io::Write;
    let name = atom::name(id).unwrap_or("?");
    let lower = |c| matches!(c, 'a'..='z' | 'ß'..='ö' | 'ø'..='ÿ');
    let plain = |c| lower(c) || matches!(c, 'A'..='Z' | '0'..='9' | '_' | 'À'..='Ö' | 'Ø'..='Þ');
    if name.starts_with(lower) && name.chars().all(plain) {
        out.extend_from_slice(name.as_bytes());
        return;
    }
    out.push(b'\'');
    for c in name.chars() {
        let _ = match c {
            '\'' | '\\' => write!(out, "\\{c}"),
            '\u{8}' => write!(out, "\\b"),
            '\t' => write!(out, "\\t"),
            '\n' => write!(out, "\\n"),
            '\u{b}' => write!(out, "\\v"),
            '\u{c}' => write!(out, "\\f"),
            '\r' => write!(out, "\\r"),
            '\0'..='\u{1f}' | '\u{80}'..='\u{9f}' => write!(out, "\\{:03o}", c as u32),
            _ => write!(out, "{c}"),
        };
    }
    out.push(b'\'');
}

/// ERTS `is_printable_string`: a non-empty proper list of printable Latin-1 characters, tabs and line
/// ends, as it is written between the quotes. Only `"` and the newline are escaped.
fn display_charlist(t: Eterm) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut cur = t;
    while cur.is_cons() {
        let c = u8::try_from(cur.head().as_small()?).ok()?;
        match c {
            b'\n' => out.extend_from_slice(b"\\n"),
            b'"' => out.extend_from_slice(b"\\\""),
            b'\t' | b'\r' | b' '..=b'~' | 0xa0.. => out.push(c),
            _ => return None,
        }
        cur = cur.tail();
    }
    (cur.is_nil() && !out.is_empty()).then_some(out)
}

enum DisplayTask {
    Term(Eterm),
    Text(&'static str),
    ListTail(Eterm),
}

fn display_into(root: Eterm, out: &mut Vec<u8>) {
    use std::io::Write;
    let mut stack = vec![DisplayTask::Term(root)];
    while let Some(task) = stack.pop() {
        match task {
            DisplayTask::Text(s) => out.extend_from_slice(s.as_bytes()),
            DisplayTask::ListTail(cur) => {
                if cur.is_nil() {
                    continue;
                }
                if cur.is_cons() {
                    out.push(b',');
                    stack.push(DisplayTask::ListTail(cur.tail()));
                    stack.push(DisplayTask::Term(cur.head()));
                } else {
                    out.push(b'|');
                    stack.push(DisplayTask::Term(cur));
                }
            }
            DisplayTask::Term(t) => {
                if t.is_float() {
                    out.extend_from_slice(format_float_e(t.float_value()).as_bytes());
                } else if t.is_bitstring() {
                    display_bitstring(t, out);
                } else if t.is_tuple() {
                    out.push(b'{');
                    stack.push(DisplayTask::Text("}"));
                    let elems = t.tuple_elems();
                    for (i, &e) in elems.iter().enumerate().rev() {
                        stack.push(DisplayTask::Term(e));
                        if i > 0 {
                            stack.push(DisplayTask::Text(","));
                        }
                    }
                } else if t.is_atom() {
                    display_atom(t.atom_id(), out);
                } else if let Some(text) = display_charlist(t) {
                    out.push(b'"');
                    out.extend_from_slice(&text);
                    out.push(b'"');
                } else if t.is_cons() {
                    out.push(b'[');
                    stack.push(DisplayTask::Text("]"));
                    stack.push(DisplayTask::ListTail(t.tail()));
                    stack.push(DisplayTask::Term(t.head()));
                } else if t.is_map() {
                    out.extend_from_slice(b"#{");
                    stack.push(DisplayTask::Text("}"));
                    for (i, (k, v)) in map::sorted_entries(t).into_iter().enumerate().rev() {
                        stack.push(DisplayTask::Term(v));
                        stack.push(DisplayTask::Text("=>"));
                        stack.push(DisplayTask::Term(k));
                        if i > 0 {
                            stack.push(DisplayTask::Text(","));
                        }
                    }
                } else if t.is_record() {
                    // `erl_printf_term.c` `RECORD_DEF`: `#M:N{K=V,...}` with the keys in the
                    // definition's atom index order.
                    let _ = write!(out, "#");
                    stack.push(DisplayTask::Text("}"));
                    let mut order: Vec<usize> = (0..record::field_count(t)).collect();
                    order.sort_by_key(|&i| record::field(t, i).atom_id());
                    for (k, &i) in order.iter().enumerate().rev() {
                        stack.push(DisplayTask::Term(record::value(t, i)));
                        stack.push(DisplayTask::Text("="));
                        stack.push(DisplayTask::Term(record::field(t, i)));
                        if k > 0 {
                            stack.push(DisplayTask::Text(","));
                        }
                    }
                    stack.push(DisplayTask::Text("{"));
                    stack.push(DisplayTask::Term(record::name(t)));
                    stack.push(DisplayTask::Text(":"));
                    stack.push(DisplayTask::Term(record::module(t)));
                } else {
                    let _ = write!(out, "{t}");
                }
            }
        }
    }
}
/// ERTS `erl_printf_term` binaries: a string only when every byte is printable ASCII
/// (`0x20..=0x7e`, so `\n` and `\t` print as numbers; only `"` is escaped).
fn display_bitstring(t: Eterm, out: &mut Vec<u8>) {
    use std::io::Write;
    let bits = crate::binary::bit_size(t);
    let bytes = crate::binary::to_bytes(t);
    let whole = (bits / 8) as usize;
    let rem = bits % 8;
    if rem == 0 && whole > 0 && bytes.iter().all(|c| (0x20..0x7f).contains(c)) {
        out.extend_from_slice(b"<<\"");
        for &c in &bytes {
            if c == b'"' {
                out.push(b'\\');
            }
            out.push(c);
        }
        out.extend_from_slice(b"\">>");
        return;
    }
    out.extend_from_slice(b"<<");
    for (i, b) in bytes[..whole].iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        let _ = write!(out, "{b}");
    }
    if rem != 0 {
        if whole > 0 {
            out.push(b',');
        }
        let _ = write!(out, "{}:{}", bytes[whole] >> (8 - rem), rem);
    }
    out.extend_from_slice(b">>");
}
fn format_float_e(f: f64) -> String {
    let s = format!("{f:.6e}");
    match s.split_once('e') {
        Some((m, e)) => {
            let (sign, digits) = match e.strip_prefix('-') {
                Some(d) => ('-', d),
                None => ('+', e),
            };
            format!("{m}e{sign}{digits:0>2}")
        }
        None => s,
    }
}
/// `os:getenv/1`: the value as a charlist, or `false`.
#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
fn b_os_getenv(p: &mut Process, a: &[Eterm]) -> BifResult {
    let name = path_text(a[0]).ok_or_else(Exc::badarg)?;
    Ok(crate::sys::env::var(&name).map_or(Eterm::FALSE, |v| heap::make_charlist(p, &v)))
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
fn b_os_getenv(p: &mut Process, a: &[Eterm]) -> BifResult {
    let Some(name) = path_text(a[0]) else {
        return Err(Exc::badarg());
    };
    match std::env::var(&name) {
        Ok(v) => Ok(heap::make_charlist(p, &v)),
        Err(_) => Ok(Eterm::FALSE),
    }
}
#[derive(Debug, PartialEq, Eq)]
enum HaltStatus {
    Code(i32),
    Abort,
    Slogan(String),
}

fn parse_halt_args(a: &[Eterm]) -> Result<(HaltStatus, bool), Exc> {
    let status = match a.first().copied() {
        None => HaltStatus::Code(0),
        Some(t) if t == crate::atom!("abort") => HaltStatus::Abort,
        Some(t) if t.is_small() => {
            let n = t.small_value();
            if n < 0 {
                return Err(Exc::badarg());
            }
            HaltStatus::Code(n as i32)
        }
        Some(t) if t.is_integer() => {
            let i = crate::bignum::Int::from_term(t).ok_or_else(Exc::badarg)?;
            if i.neg {
                return Err(Exc::badarg());
            }
            HaltStatus::Code(i.mag.first().copied().unwrap_or(0) as i32)
        }
        Some(t) if t.is_list() => {
            let mut s = String::new();
            let mut cur = t;
            while cur.is_cons() {
                let cp = cur
                    .head()
                    .as_small()
                    .and_then(|v| u32::try_from(v).ok())
                    .and_then(char::from_u32)
                    .ok_or_else(Exc::badarg)?;
                s.push(cp);
                cur = cur.tail();
            }
            if !cur.is_nil() {
                return Err(Exc::badarg());
            }
            HaltStatus::Slogan(s)
        }
        Some(_) => return Err(Exc::badarg()),
    };
    let mut flush = true;
    if let Some(&opts) = a.get(1) {
        let mut cur = opts;
        while cur.is_cons() {
            let opt = cur.head();
            if !opt.is_tuple() {
                return Err(Exc::badarg());
            }
            let [k, v] = opt.tuple_elems() else {
                return Err(Exc::badarg());
            };
            if *k != crate::atom!("flush") || !v.is_boolean() {
                return Err(Exc::badarg());
            }
            flush = *v == Eterm::TRUE;
            cur = cur.tail();
        }
        if !cur.is_nil() {
            return Err(Exc::badarg());
        }
    }
    Ok((status, flush))
}

/// `erlang:halt/0,1,2`: validates status and options, flushes if requested, and terminates.
#[cfg(target_arch = "wasm32")]
fn b_halt(_: &mut Process, a: &[Eterm]) -> BifResult {
    let (status, flush) = parse_halt_args(a)?;
    #[cfg(target_os = "wasi")]
    if flush {
        use std::io::Write;
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
    }
    #[cfg(not(target_os = "wasi"))]
    let _ = flush;
    let code = match status {
        HaltStatus::Code(code) => code,
        HaltStatus::Abort => 134,
        HaltStatus::Slogan(msg) => {
            if !msg.is_empty() {
                let _ = crate::sys::fd::write_fd_all(2, format!("{msg}\n").as_bytes());
            }
            1
        }
    };
    crate::wasm::request_halt(code);
    Err(Exc {
        class: EXC_KILL,
        reason: Eterm::NIL,
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn b_halt(_: &mut Process, a: &[Eterm]) -> BifResult {
    use std::io::Write;
    let (status, flush) = parse_halt_args(a)?;
    if flush {
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
    }
    match status {
        HaltStatus::Code(code) => std::process::exit(code),
        HaltStatus::Abort => std::process::abort(),
        HaltStatus::Slogan(msg) => {
            if !msg.is_empty() {
                let _ = writeln!(std::io::stderr(), "{msg}");
            }
            std::process::exit(1)
        }
    }
}
/// `init:get_plain_arguments/0`.
fn b_plain_arguments(p: &mut Process, _: &[Eterm]) -> BifResult {
    let args = crate::exports::PLAIN_ARGS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let items: Vec<Eterm> = args.iter().map(|s| heap::make_charlist(p, s)).collect();
    Ok(heap::make_list(p, &items))
}
/// Read an ETF term directly from the linked BEAM metadata.
fn module_info_etf(p: &mut Process, bytes: &[u8]) -> BifResult {
    if bytes.is_empty() {
        return Ok(Eterm::NIL);
    }
    charge(p, (bytes.len() / 16) as i64);
    let mut scratch = crate::nif::heap::Heap::new();
    let term = crate::dist::etf::decode(bytes, &mut scratch).map_err(|_| Exc::badarg())?;
    Ok(crate::nif_bridge::from_nif(term, p))
}

/// `erlang:get_module_info/1,2`.
fn b_get_module_info(p: &mut Process, a: &[Eterm]) -> BifResult {
    let module = a[0];
    if !module.is_atom() || !crate::on_load::is_available(module) {
        return Err(Exc::badarg());
    }
    let id = module.atom_id();
    let data = crate::program::module_reflection(id);
    if !crate::program::is_callable(id) || data.is_none() && !crate::program::has_module(id) {
        return Err(Exc::badarg());
    }
    let value = |p: &mut Process, item: Eterm| {
        Ok(
            match item
                .is_atom()
                .then(|| crate::atom::name(item.atom_id()))
                .flatten()
            {
                Some("module") => module,
                Some("attributes") => {
                    let bytes = match &data {
                        Some(data) => data.attributes().ok_or_else(Exc::badarg)?,
                        None => &[],
                    };
                    module_info_etf(p, bytes)?
                }
                Some("compile") => {
                    let bytes = match &data {
                        Some(data) => data.compile().ok_or_else(Exc::badarg)?,
                        None => &[],
                    };
                    module_info_etf(p, bytes)?
                }
                Some("md5") => data
                    .as_ref()
                    .map_or(Eterm::NIL, |data| heap::make_binary(p, data.md5())),
                Some("exports") => {
                    let exports: Vec<_> = crate::program::module_exports(id)
                        .into_iter()
                        .map(|(fun, arity)| {
                            heap::make_tuple(
                                p,
                                &[Eterm::from_atom(fun), Eterm::small(arity as i64)],
                            )
                        })
                        .collect();
                    heap::make_list(p, &exports)
                }
                Some("native") => Eterm::FALSE,
                // The functions of a loaded library: none before `erlang:load_nif/2` succeeds.
                Some("nifs") => {
                    let library = crate::atom::name(id).and_then(crate::nif::loaded_module);
                    let nifs: Vec<_> = library
                        .iter()
                        .flat_map(|library| library.exports())
                        .map(|nif| heap::make_tuple(p, &[Eterm::from_atom(nif.name), Eterm::small(i64::from(nif.arity))]))
                        .collect();
                    heap::make_list(p, &nifs)
                }
                // Not kept in the image on purpose; it lacks the functions nothing calls too.
                // (`native_addresses` is `[]` in OTP 29.1.2.)
                Some("functions" | "native_addresses") => Eterm::NIL,
                _ => return Err(Exc::badarg()),
            },
        )
    };
    if let Some(&item) = a.get(1) {
        return value(p, item);
    }
    let keys = [
        crate::atom!("module"),
        crate::atom!("exports"),
        crate::atom!("attributes"),
        crate::atom!("compile"),
        crate::atom!("md5"),
    ];
    let mut result = Vec::with_capacity(keys.len());
    for key in keys {
        let item = value(p, key)?;
        result.push(heap::make_tuple(p, &[key, item]));
    }
    Ok(heap::make_list(p, &result))
}

/// `erlang:display_string/1,2`: writes a string (charlist or binary) to stdout / stderr.
fn b_display_string(_: &mut Process, a: &[Eterm]) -> BifResult {
    #[cfg(not(target_arch = "wasm32"))]
    use std::io::Write;
    let (dev, s) = if a.len() == 2 {
        (a[0], a[1])
    } else {
        (crate::atom!("stdout"), a[0])
    };
    let text = if s.is_binary() {
        String::from_utf8_lossy(&crate::binary::to_bytes(s)).into_owned()
    } else {
        path_text(s).ok_or_else(Exc::badarg)?
    };
    if dev == crate::atom!("stderr") {
        #[cfg(target_arch = "wasm32")]
        let _ = crate::sys::fd::write_fd_all(2, text.as_bytes());
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut e = std::io::stderr().lock();
            let _ = e.write_all(text.as_bytes());
            let _ = e.flush();
        }
    } else if dev == crate::atom!("stdout") {
        #[cfg(target_arch = "wasm32")]
        crate::sys::fd::write_stdout(text.as_bytes());
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut o = std::io::stdout().lock();
            let _ = o.write_all(text.as_bytes());
            let _ = o.flush();
        }
    } else {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}
/// CPU availability is fixed for the life of the runtime, like its scheduler set.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn logical_cpus() -> usize {
    static LOGICAL_CPUS: OnceLock<usize> = OnceLock::new();
    *LOGICAL_CPUS.get_or_init(|| crate::sys::thread::available_parallelism().map_or(1, |n| n.get()))
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn logical_cpus() -> usize {
    1
}

#[cfg(target_arch = "wasm32")]
fn check_io(_: &mut Process) -> Eterm {
    Eterm::NIL
}

/// The runtime uses one shared kernel poll set.
#[cfg(not(target_arch = "wasm32"))]
fn check_io(p: &mut Process) -> Eterm {
    let stats = crate::io_poller::stats();
    let backend = atom::atom(stats.backend);
    let max_fds = stats
        .max_fds
        .map_or(Eterm::UNDEFINED, |limit| heap::make_uint(p, limit));
    let (active, entries, threads) = stats.watched_fds.map_or((0, 0, 0), |watched| {
        // The poller also registers its wake descriptor.
        (watched as i64, watched as i64 + 1, 1)
    });
    let entries = [
        (crate::atom!("name"), crate::atom!("beamrt_poll")),
        (crate::atom!("primary"), backend),
        (crate::atom!("kernel_poll"), backend),
        (crate::atom!("fallback"), Eterm::FALSE),
        (crate::atom!("max_fds"), max_fds),
        (crate::atom!("total_poll_set_size"), Eterm::small(entries)),
        (crate::atom!("active_fds"), Eterm::small(active)),
        (crate::atom!("poll_threads"), Eterm::small(threads)),
    ]
    .map(|(key, value)| heap::make_tuple(p, &[key, value]));
    let set = heap::make_list(p, &entries);
    heap::make_list(p, &[set])
}

/// `erlang:system_info/1` (the items closed-world programs and benchmarks ask for).
struct MemorySnapshot {
    total: u64,
    processes: u64,
    processes_used: u64,
    system: u64,
    atom: u64,
    atom_used: u64,
    binary: u64,
    code: u64,
    /// The executable's literal areas (part of `code`, as in ERTS).
    literal: u64,
    ets: u64,
}

impl MemorySnapshot {
    fn collect(p: &Process) -> Self {
        let ets = crate::ets::all_tables()
            .iter()
            .fold(0u64, |acc, table| {
                acc.saturating_add((table.memory_words() as u64).saturating_mul(8))
            });
        let atom_used = (crate::atom::count() as u64).saturating_mul(32);
        let atom = atom_used;
        let binary = crate::alloc_info::binary_bytes();
        let (_, pterm_bytes) = crate::ets::pterm::info();
        let literal = crate::heap::literal_bytes() as u64;
        let code = (pterm_bytes as u64).saturating_add(literal);
        // Process heaps and message fragments: the blocks in use, and their allocations
        // (blocks parked in the block pools included). Not the `ProcCell`s or stacks.
        let (eheap_used, eheap_allocated) = crate::alloc_info::eheap_bytes();
        // (The caller's messages are among the blocks in use already.)
        let self_heap = p.memory_bytes_but_messages() as u64;
        let processes_used = eheap_used.max(self_heap);
        let processes = eheap_allocated.max(processes_used);
        let system = atom
            .saturating_add(binary)
            .saturating_add(code)
            .saturating_add(ets);
        let total = processes.saturating_add(system);
        Self {
            total,
            processes,
            processes_used,
            system,
            atom,
            atom_used,
            binary,
            code,
            literal,
            ets,
        }
    }

    /// Bytes reported for an alloc_util allocator by `{memory_internal, ...}`: process
    /// heaps, binaries and ETS as erlang:memory/0 classifies them; the literal areas are
    /// `literal_alloc`'s; atoms and the rest of code are charged to `sl_alloc` so that
    /// `total` covers the areas `allocated_areas` reports.
    fn alloc_bytes(&self, alloc: &str) -> u64 {
        match alloc {
            "eheap_alloc" => self.processes,
            "binary_alloc" => self.binary,
            "ets_alloc" => self.ets,
            "literal_alloc" => self.literal,
            "sl_alloc" => self.sl_bytes(),
            _ => 0,
        }
    }

    /// Atoms and the code outside the literal areas (persistent terms).
    fn sl_bytes(&self) -> u64 {
        self.atom.saturating_add(self.code.saturating_sub(self.literal))
    }

    fn get(&self, key: Eterm) -> Option<u64> {
        let name = atom::name(key.atom_id()).filter(|_| key.is_atom())?;
        match name {
            "total" => Some(self.total),
            "processes" => Some(self.processes),
            "processes_used" => Some(self.processes_used),
            "system" => Some(self.system),
            "atom" => Some(self.atom),
            "atom_used" => Some(self.atom_used),
            "binary" => Some(self.binary),
            "code" => Some(self.code),
            "ets" => Some(self.ets),
            _ => None,
        }
    }
}

use crate::alloc_info::ALLOC_UTIL_ALLOCATORS;

fn b_memory0(p: &mut Process, _: &[Eterm]) -> BifResult {
    let snap = MemorySnapshot::collect(p);
    let pairs = [
        ("total", snap.total),
        ("processes", snap.processes),
        ("processes_used", snap.processes_used),
        ("system", snap.system),
        ("atom", snap.atom),
        ("atom_used", snap.atom_used),
        ("binary", snap.binary),
        ("code", snap.code),
        ("ets", snap.ets),
    ];
    let mut items = Vec::with_capacity(pairs.len());
    for (k, v) in pairs {
        let val = heap::make_int_i128(p, v as i128);
        items.push(heap::make_tuple(p, &[atom::atom(k), val]));
    }
    Ok(heap::make_list(p, &items))
}

fn b_memory1(p: &mut Process, a: &[Eterm]) -> BifResult {
    let arg = a[0];
    let snap = MemorySnapshot::collect(p);
    if arg.is_atom() {
        let bytes = snap.get(arg).ok_or_else(Exc::badarg)?;
        return Ok(heap::make_int_i128(p, bytes as i128));
    }
    let len = arg.proper_list_len().ok_or_else(Exc::badarg)?;
    let mut items = Vec::with_capacity(len);
    for key in arg.list_iter() {
        let bytes = snap.get(key).ok_or_else(Exc::badarg)?;
        let val = heap::make_int_i128(p, bytes as i128);
        items.push(heap::make_tuple(p, &[key, val]));
    }
    Ok(heap::make_list(p, &items))
}

/// A figure that is told as a small integer.
fn number(n: usize) -> Eterm {
    Eterm::small(n as i64)
}

by_item! {
/// `system_info/1`. A process of an island is told what the program was built for and may do, and
/// what its own scope has. The rest is about the instance and the machine.
fn b_system_info(p, a), SYSTEM_INFO: a[0];
    "schedulers" | "schedulers_online" => any Ok(number(scheduler::runtime().schedulers.len())),
    "logical_processors" | "logical_processors_available" | "logical_processors_online" => any Ok(number(logical_cpus())),
    "wordsize" => any Ok(number(8)),
    "message_queue_data" => any Ok(crate::mailbox::MessageQueueData::default().atom()),
    "dynamic_trace" => any Ok(crate::atom!("none")),
    "otp_release" => any Ok(heap::make_charlist(p, "29")),
    "system_version" => any Ok(heap::make_charlist(p, "Erlang/OTP 29 [beamc-aot]\n")),
    "version" => any Ok(heap::make_charlist(p, "beamrt")),
    "machine" => any Ok(heap::make_charlist(p, "BEAM")),
    "system_architecture" => any {
        let arch = format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS);
        Ok(heap::make_charlist(p, &arch))
    },
    "process_count" => any Ok(number(p.scope.process_count())),
    "atom_count" => any Ok(number(atom::count())),
    "dirty_cpu_schedulers" | "dirty_cpu_schedulers_online" => any {
        Ok(number(crate::nif::dirty_scheduler_count(
            crate::nif::DirtyKind::Cpu,
        )))
    },
    "dirty_io_schedulers" => any {
        Ok(number(crate::nif::dirty_scheduler_count(
            crate::nif::DirtyKind::Io,
        )))
    },
    "thread_pool_size" => any Ok(number(0)),
    "emu_flavor" => any Ok(crate::atom!("aot")),
    "os_type" => any crate::bif_ext::os_type(p, &[]),
    "max_heap_size" => any Ok(crate::max_heap::MaxHeap::current_default().as_map(p)),
    "system_logger" => root Ok(crate::system_logger::get()),
    "dist_ctrl" => root Ok(crate::dist::control::dist_ctrl(p)),
    "sequential_tracer" => root crate::trace::seq_tracer_info(p, a[0]),
    "alloc_util_allocators" => root {
        let names: Vec<Eterm> = ALLOC_UTIL_ALLOCATORS.iter().map(|n| atom::atom(n)).collect();
        Ok(heap::make_list(p, &names))
    },
    "allocated_areas" => root {
        // The areas erlang:memory/0 reads beside the allocators: atoms and code.
        let snap = MemorySnapshot::collect(p);
        let atom_used = heap::make_int_i128(p, i128::from(snap.atom_used));
        let atom_all = heap::make_int_i128(p, i128::from(snap.atom));
        let code = heap::make_int_i128(p, i128::from(snap.code));
        let a = heap::make_tuple(p, &[crate::atom!("atom_space"), atom_all, atom_used]);
        let c = heap::make_tuple(p, &[crate::atom!("loaded_code"), code]);
        Ok(heap::make_list(p, &[a, c]))
    },
    "ethread_info" => root {
        let mk_str = |p: &mut Process, s: &str| heap::make_charlist(p, s);
        let mk_3 = |p: &mut Process, k: &str, v: &str, ops: &[&str]| {
            let ks = mk_str(p, k);
            let vs = mk_str(p, v);
            let list: Vec<Eterm> = ops.iter().map(|s| mk_str(p, s)).collect();
            let ls = heap::make_list(p, &list);
            heap::make_tuple(p, &[ks, vs, ls])
        };
        let mk_2 = |p: &mut Process, k: &str, v: &str| {
            let ks = mk_str(p, k);
            let vs = mk_str(p, v);
            heap::make_tuple(p, &[ks, vs])
        };
        let items = [
            mk_3(
                p,
                "32-bit native atomics",
                "ethread",
                &[
                    "ethr_native_atomic32_dec_mb()",
                    "ethr_native_atomic32_inc_mb()",
                    "ethr_native_atomic32_add_mb()",
                    "ethr_native_atomic32_read()",
                    "ethr_native_atomic32_add_return_mb()",
                    "ethr_native_atomic32_set_mb()",
                    "ethr_native_atomic32_set_relb()",
                    "ethr_native_atomic32_set()",
                    "ethr_native_atomic32_xchg_mb()",
                    "ethr_native_atomic32_cmpxchg_mb()",
                ],
            ),
            mk_3(
                p,
                "64-bit native atomics",
                "ethread",
                &[
                    "ethr_native_atomic64_dec_mb()",
                    "ethr_native_atomic64_inc_mb()",
                    "ethr_native_atomic64_add_mb()",
                    "ethr_native_atomic64_read()",
                    "ethr_native_atomic64_add_return_mb()",
                    "ethr_native_atomic64_set_mb()",
                    "ethr_native_atomic64_set_relb()",
                    "ethr_native_atomic64_set()",
                    "ethr_native_atomic64_xchg_mb()",
                    "ethr_native_atomic64_cmpxchg_mb()",
                ],
            ),
            mk_3(
                p,
                "Double word native atomics",
                "ethread",
                &["ethr_native_dw_atomic_cmpxchg_mb()"],
            ),
            mk_2(p, "Native spinlocks", "ethread"),
            mk_2(p, "Native rw-spinlocks", "ethread"),
        ];
        Ok(heap::make_list(p, &items))
    },
    "endian" => any Ok(atom::atom(if cfg!(target_endian = "big") { "big" } else { "little" })),
    "smp_support" | "threads" => any Ok(Eterm::from_bool(!cfg!(target_arch = "wasm32"))),
    "debug_compiled" | "lock_checking" | "lock_counting" | "ets_always_compress" => any Ok(Eterm::FALSE),
    "build_type" => any Ok(crate::atom!("opt")),
    "heap_type" => any Ok(crate::atom!("private")),
    "nif_version" => any Ok(heap::make_charlist(p, "2.18")),
    "process_limit" => any Ok(number(crate::exports::process_limit())),
    "port_limit" => any Ok(number(1 << 16)),
    "atom_limit" => any Ok(number(1 << 20)),
    "ets_limit" => any Ok(number(1 << 26)),
    "port_count" | "start_time" | "creation" => any Ok(number(0)),
    "ets_count" => any Ok(number(crate::ets::all_tables().len())),
    "scheduler_id" => any Ok(number(scheduler::scheduler_id(p))),
    "time_warp_mode" => any Ok(crate::atom!("no_time_warp")),
    "time_correction" => any Ok(Eterm::TRUE),
    "fullsweep_after" => any Ok(heap::make_tuple(p, &[a[0], number(p.heap.fullsweep_after as usize)])),
    "min_heap_size" => any Ok(heap::make_tuple(p, &[a[0], number(crate::process::MIN_HEAP_SIZE)])),
    "min_bin_vheap_size" => any Ok(heap::make_tuple(p, &[a[0], number(crate::process::MIN_BIN_VHEAP_SIZE)])),
    "kernel_poll" => root Ok(Eterm::from_bool(!cfg!(target_arch = "wasm32"))),
    "check_io" => root Ok(check_io(p)),
    "driver_version" => root Ok(heap::make_charlist(p, "3.3")),
    "os_version" => root {
        let (major, minor, patch) = os_version_tuple();
        Ok(heap::make_tuple(p, &[number(major), number(minor), number(patch)]))
    },
    _ => match *flag_or_item(a[0]) {
        [item, first] => system_info_of(p, &[item, first]),
        [item, first, second] => system_info_of(p, &[item, first, second]),
        _ => Err(Exc::badarg()),
    },
}

by_item! {
/// `system_info/1` of a tuple, given its elements.
fn system_info_of(p, a), SYSTEM_INFO_OF: a[0];
    "wordsize" => any match a[1..] {
        [which] if which == crate::atom!("internal") || which == crate::atom!("external") => Ok(number(8)),
        _ => Err(Exc::badarg()),
    },
    "allocator" => root {
        let [_, alloc] = *a else { return Err(Exc::badarg()) };
        let snap = MemorySnapshot::collect(p);
        let other = (snap.ets, snap.sl_bytes(), snap.literal);
        crate::alloc_info::info(p, alloc, other).ok_or_else(Exc::badarg)
    },
    "memory_internal" => root {
        let [_, reference, opts] = *a else { return Err(Exc::badarg()) };
        if !reference.is_ref() || opts.proper_list_len().is_none() {
            return Err(Exc::badarg());
        }
        let mut allocs = Vec::new();
        for opt in opts.list_iter() {
            let Some(name) = atom::name(opt.atom_id()).filter(|_| opt.is_atom()) else {
                return Err(Exc::badarg());
            };
            if !matches!(
                name,
                "temp_alloc"
                    | "eheap_alloc"
                    | "binary_alloc"
                    | "ets_alloc"
                    | "driver_alloc"
                    | "sl_alloc"
                    | "ll_alloc"
                    | "fix_alloc"
                    | "std_alloc"
                    | "sys_alloc"
                    | "mseg_alloc"
                    | "literal_alloc"
                    | "test_alloc"
                    | "exec_alloc"
            ) {
                return Err(Exc::badarg());
            }
            allocs.push(opt);
        }
        // erlang:memory/0,1 (stock erlang.erl) folds the replies of every aux
        // work thread: the first carries beamrt's memory snapshot as alloc_util
        // block sizes, the others nothing (`no_aux_work_threads() - 1` replies).
        let snap = MemorySnapshot::collect(p);
        let replies = scheduler::runtime().schedulers.len();
        for id in 1..=replies {
            let msg = OwnedTerm::build(|f| {
                let ref_copy = heap::copy_term(reference, f);
                let mut entries = Vec::with_capacity(allocs.len());
                if id == 1 {
                    for &alloc in &allocs {
                        let size =
                            snap.alloc_bytes(atom::name(alloc.atom_id()).unwrap_or(""));
                        let sz = heap::make_int_i128(f, i128::from(size));
                        let size_t = heap::make_tuple(f, &[crate::atom!("size"), sz]);
                        let sizes = heap::make_list(f, &[size_t]);
                        let block = heap::make_tuple(f, &[alloc, sizes]);
                        let blocks_l = heap::make_list(f, &[block]);
                        let blocks =
                            heap::make_tuple(f, &[crate::atom!("blocks"), blocks_l]);
                        let mbcs_l = heap::make_list(f, &[blocks]);
                        let mbcs = heap::make_tuple(f, &[crate::atom!("mbcs"), mbcs_l]);
                        let data = heap::make_list(f, &[mbcs]);
                        entries.push(heap::make_tuple(f, &[alloc, Eterm::small(0), data]));
                    }
                }
                let info = heap::make_list(f, &entries);
                heap::make_tuple(f, &[ref_copy, Eterm::small(id as i64), info])
            });
            p.enqueue_msg(msg, false);
        }
        Ok(Eterm::TRUE)
    },
    _ => Err(Exc::badarg()),
}

/// `erlang:raise(Class, Reason, Stacktrace)`: raises (`badarg` for an invalid class).
fn b_raise(_: &mut Process, a: &[Eterm]) -> BifResult {
    let class = if a[0] == Eterm::from_atom(abi::ATOM_ERROR) {
        abi::EXC_ERROR
    } else if a[0] == Eterm::from_atom(abi::ATOM_EXIT) {
        abi::EXC_EXIT
    } else if a[0] == Eterm::from_atom(abi::ATOM_THROW) {
        abi::EXC_THROW
    } else {
        return Err(Exc::badarg());
    };
    Err(Exc {
        class,
        reason: a[1],
    })
}

fn b_system_flag(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] == crate::atom!("sequential_tracer") {
        crate::trace::seq_tracer_set(args[1])
    } else if args[0] == crate::atom!("reset_seq_trace") {
        crate::trace::seq_reset(args[1])
    } else if args[0] == crate::atom!("system_logger") {
        crate::system_logger::set(args[1])
    } else {
        crate::bif_apps::system_flag(p, args)
    }
}

// ---- ports ----
fn b_open_port(p: &mut Process, a: &[Eterm]) -> BifResult {
    crate::port::open_port(p, a[0], a[1])
}
fn b_port_command(p: &mut Process, a: &[Eterm]) -> BifResult {
    let opts = a.get(2).copied().unwrap_or(Eterm::NIL);
    crate::port::port_command_opts(p, a[0], a[1], opts).map(Eterm::from_bool)
}
fn b_port_control(p: &mut Process, a: &[Eterm]) -> BifResult {
    crate::port::port_control(p, a[0], a[1], a[2])
}
#[cfg(any(unix, test))]
fn parse_os_version(release: &str) -> (usize, usize, usize) {
    let mut parts = [0usize; 3];
    for (slot, seg) in parts.iter_mut().zip(release.split('.')) {
        let digits: String = seg.chars().take_while(|c| c.is_ascii_digit()).collect();
        if digits.is_empty() {
            break;
        }
        *slot = digits.parse().unwrap_or(0);
    }
    (parts[0], parts[1], parts[2])
}

fn os_version_tuple() -> (usize, usize, usize) {
    #[cfg(unix)]
    {
        let mut uts: libc::utsname = unsafe { core::mem::zeroed() };
        if unsafe { libc::uname(&mut uts) } == 0 {
            let release = unsafe { core::ffi::CStr::from_ptr(uts.release.as_ptr()) };
            if let Ok(s) = release.to_str() {
                return parse_os_version(s);
            }
        }
    }
    (0, 0, 0)
}

fn b_port_info(p: &mut Process, a: &[Eterm]) -> BifResult {
    let value = match crate::port::internal_info(p, a)? {
        v if v == Eterm::BADARG || v == crate::atom!("badtype") => return Err(Exc::badarg()),
        v => v,
    };
    if a.len() == 1 && value.is_cons() {
        let os_pid_atom = crate::atom!("os_pid");
        let name_atom = crate::atom!("name");
        let reg_pair =
            match crate::port::internal_info(p, &[a[0], crate::atom!("registered_name")]) {
                Ok(pair) if pair.is_tuple() && pair.tuple_elems().len() == 2 => Some(pair),
                _ => None,
            };
        let mut items = Vec::with_capacity(8);
        for item in value.list_iter() {
            if item.is_tuple() {
                if let &[k, v] = item.tuple_elems() {
                    if k == os_pid_atom && v == Eterm::UNDEFINED {
                        continue;
                    }
                    items.push(item);
                    if k == name_atom {
                        if let Some(reg) = reg_pair {
                            items.push(reg);
                        }
                    }
                    continue;
                }
            }
            items.push(item);
        }
        return Ok(heap::make_list(p, &items));
    }
    Ok(value)
}
fn b_port_close(p: &mut Process, a: &[Eterm]) -> BifResult {
    crate::port::port_close(p, a[0])?;
    Ok(Eterm::TRUE)
}
fn b_port_connect(p: &mut Process, a: &[Eterm]) -> BifResult {
    crate::port::port_connect(p, a[0], a[1])?;
    Ok(Eterm::TRUE)
}

fn b_counters_new(p: &mut Process, args: &[Eterm]) -> BifResult {
    // OTP accepts an empty option list or a single backend selection.
    let options = args[1];
    if options.is_cons() && !options.tail().is_nil() {
        return Err(Exc::badarg());
    }
    bif_ext::counters_new(p, args)
}

// ------------------------------------------------------------------------------------------
// Registry
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub struct BifEntry {
    pub module: &'static str,
    pub name: &'static str,
    pub arity: u8,
    /// A direct-call slot standing in for a BIF of a [`BifFamily`]: the call resolves it
    /// through the registry (see [`resolve_family_direct`]).
    pub family: bool,
    pub f: BifFn,
    /// It is for the root scope alone: what [`right!`] made `f` say.
    #[cfg(test)]
    pub(crate) root: bool,
}

/// The BIFs and preloaded NIF that an executable links only when its program can call them
/// (`beamc_core::abi_names::bif_family`). The registry is [`BIFS`] followed by the linked
/// families, in link order.
pub struct BifFamily {
    /// Preloaded NIF module name. Control families may span several BIF modules.
    pub module: &'static str,
    pub entries: &'static [BifEntry],
    pub(crate) preloaded_nif: Option<fn() -> &'static crate::nif::ffi::ErlNifEntry>,
}

/// The function of a table entry, which says who may call it: processes of `any` scope, or of the
/// `root` scope only. An entry that says neither does not compile. What is for the root scope looks
/// at the caller's scope first, whichever way the call came; nothing else does. A builtin is `any`
/// only if hostile arguments get no more from it than an error and time and memory in proportion
/// to what the scope may hold, and if it names nothing outside the caller's scope.
///
/// Where the right depends on what a builtin is asked for, it has a table of its own ([`by_item!`]).
macro_rules! right {
    (any $f:path) => {
        $f
    };
    (root $f:path) => {{
        fn checked(p: &mut Process, args: &[Eterm]) -> BifResult {
            permitted!(root p);
            $f(p, args)
        }
        checked
    }};
}

/// What a process of an island gets for a builtin that is not for it.
#[cold]
#[inline(never)]
fn refused() -> BifResult {
    Err(Exc::error(crate::atom!("notsup")))
}

macro_rules! bif_family {
    ($symbol:literal, $family:ident, $module:literal, $preloaded:expr; $( $name:literal / $arity:literal => $right:ident $f:path ),* $(,)?) => {
        #[export_name = $symbol]
        pub static $family: BifFamily = BifFamily {
            module: $module,
            preloaded_nif: $preloaded,
            entries: &[
                $( BifEntry { module: $module, name: $name, arity: $arity, family: false, f: right!($right $f), #[cfg(test)] root: same_name(stringify!($right), "root") }, )*
            ],
        };
    };
}

// The regex engine is linked into an executable only when its program can call `re`.
bif_family!("beamrt_bif_family_re", RE_FAMILY, "re", None;
    "compile"/1 => any crate::re::compile,
    "compile"/2 => any crate::re::compile,
    "import"/1 => any crate::re::import,
    "inspect"/2 => any crate::re::inspect,
    "internal_run"/4 => any crate::re::internal_run,
    "run"/2 => any crate::re::run,
    "run"/3 => any crate::re::run,
    "replace"/3 => any crate::re::replace,
    "replace"/4 => any crate::re::replace,
    "split"/2 => any crate::re::split,
    "split"/3 => any crate::re::split,
    "version"/0 => any crate::re::version,
);
bif_family!("beamrt_bif_family_ets", ETS_FAMILY, "ets", None;
    "new"/2 => any crate::bif_ext::ets_new,
    "insert"/2 => any crate::bif_ext::ets_insert,
    "insert_new"/2 => any crate::bif_ext::ets_insert_new,
    "lookup"/2 => any crate::bif_ext::ets_lookup,
    "lookup_element"/3 => any crate::bif_ext::ets_lookup_element,
    "lookup_element"/4 => any crate::bif_ext::ets_lookup_element,
    "member"/2 => any crate::bif_ext::ets_member,
    "delete"/1 => any crate::bif_ext::ets_delete_table,
    "delete"/2 => any crate::bif_ext::ets_delete,
    "delete_object"/2 => any crate::bif_ext::ets_delete_object,
    "delete_all_objects"/1 => any crate::bif_ext::ets_delete_all_objects,
    "take"/2 => any crate::bif_ext::ets_take,
    "update_counter"/3 => any crate::bif_ext::ets_update_counter,
    "update_counter"/4 => any crate::bif_ext::ets_update_counter,
    "update_element"/3 => any crate::bif_ext::ets_update_element,
    "update_element"/4 => any crate::bif_ext::ets_update_element,
    "info"/1 => any crate::bif_ext::ets_info,
    "info"/2 => any crate::bif_ext::ets_info,
    "tab2list"/1 => any crate::bif_ext::ets_tab2list,
    "first"/1 => any crate::bif_ext::ets_first,
    "last"/1 => any crate::bif_ext::ets_last,
    "next"/2 => any crate::bif_ext::ets_next,
    "prev"/2 => any crate::bif_ext::ets_prev,
    "first_lookup"/1 => any crate::bif_ext::ets_first_lookup,
    "last_lookup"/1 => any crate::bif_ext::ets_last_lookup,
    "next_lookup"/2 => any crate::bif_ext::ets_next_lookup,
    "prev_lookup"/2 => any crate::bif_ext::ets_prev_lookup,
    "select"/1 => any crate::bif_ext::ets_select_cont,
    "select"/2 => any crate::bif_ext::ets_select,
    "select"/3 => any crate::bif_ext::ets_select3,
    "select_reverse"/1 => any crate::bif_ext::ets_select_cont,
    "select_reverse"/2 => any crate::bif_ext::ets_select_reverse2,
    "select_reverse"/3 => any crate::bif_ext::ets_select_reverse3,
    "select_replace"/2 => any crate::bif_ext::ets_select_replace,
    "select_count"/2 => any crate::bif_ext::ets_select_count,
    "select_delete"/2 => any crate::bif_ext::ets_select_delete,
    "internal_select_delete"/2 => any crate::bif_ext::ets_select_delete,
    "match"/1 => any crate::bif_ext::ets_select_cont,
    "match"/2 => any crate::bif_ext::ets_match,
    "match"/3 => any crate::bif_ext::ets_match3,
    "match_object"/1 => any crate::bif_ext::ets_select_cont,
    "match_object"/2 => any crate::bif_ext::ets_match_object,
    "match_object"/3 => any crate::bif_ext::ets_match_object3,
    "match_spec_compile"/1 => any crate::bif_ext::ets_match_spec_compile,
    "is_compiled_ms"/1 => any crate::bif_ext::ets_is_compiled_ms,
    "match_spec_run_r"/3 => any crate::bif_ext::ets_match_spec_run_r,
    "internal_delete_all"/2 => any crate::bif_ext::ets_internal_delete_all,
    "internal_request_all"/0 => any crate::bif_ext::ets_internal_request_all,
    "rename"/2 => any crate::bif_ext::ets_rename,
    "setopts"/2 => any crate::bif_ext::ets_setopts,
    "slot"/2 => any crate::bif_ext::ets_slot,
    "whereis"/1 => any crate::bif_ext::ets_whereis,
    "give_away"/3 => any crate::bif_ext::ets_give_away,
    "all"/0 => any crate::bif_ext::ets_all,
    "safe_fixtable"/2 => any crate::bif_ext::ets_safe_fixtable,
);

bif_family!("beamrt_bif_family_prim_file", PRIM_FILE_FAMILY, "prim_file", Some(crate::prim_file::entry);
    "internal_name2native"/1 => root crate::prim_file::name_to_native,
    "internal_native2name"/1 => root crate::prim_file::native_to_name,
    "internal_normalize_utf8"/1 => root crate::prim_file::normalize_utf8,
    "is_translatable"/1 => root crate::prim_file::is_translatable,
);
bif_family!("beamrt_bif_family_prim_buffer", PRIM_BUFFER_FAMILY, "prim_buffer", Some(crate::prim_buffer::entry););
bif_family!("beamrt_bif_family_zlib", ZLIB_FAMILY, "zlib", Some(crate::zlib::entry););
bif_family!("beamrt_bif_family_load_nif", LOAD_NIF_FAMILY, "erlang", None;
    "load_nif"/2 => root b_load_nif,
);

bif_family!("beamrt_bif_family_erts_debug", ERTS_DEBUG_FAMILY, "erts_debug", None;
    "same"/2 => root crate::erts_debug::same,
    "flat_size"/1 => root crate::erts_debug::size::<false>,
    "size_shared"/1 => root crate::erts_debug::size::<true>,
    "copy_shared"/2 => root crate::erts_debug::copy_shared,
    "unaligned_bitstring"/2 => root crate::erts_debug::unaligned_bitstring,
    "map_info"/1 => root crate::erts_debug::map_info,
    "dist_ext_to_term"/2 => root crate::erts_debug::dist_ext_to_term,
    "dirty"/3 => root crate::erts_debug::dirty,
    "dirty_cpu"/2 => root crate::erts_debug::dirty_cpu,
    "dirty_io"/2 => root crate::erts_debug::dirty_io,
    "set_internal_state"/2 => root crate::erts_debug::set_internal_state,
    "get_internal_state"/1 => root crate::erts_debug::get_internal_state,
    "instructions"/0 => root crate::erts_debug::instructions,
    "interpreter_size"/0 => root crate::erts_debug::interpreter_size,
    "breakpoint"/2 => root crate::erts_debug::breakpoint,
    "disassemble"/1 => root crate::erts_debug::disassemble,
    "lcnt_clear"/0 => root crate::erts_debug::lcnt_disabled,
    "lcnt_collect"/0 => root crate::erts_debug::lcnt_disabled,
    "alloc_blocks_size"/1 => root crate::erts_debug::alloc_blocks_size,
);

macro_rules! control_families {
    ($( $family:ident, $symbol:literal; $( $m:literal : $n:literal / $a:literal => $f:path ),+ $(,)? );+ $(;)?) => {
        $(
            #[export_name = $symbol]
            static $family: BifFamily = BifFamily {
                module: "erlang",
                preloaded_nif: None,
                entries: &[
                    $( BifEntry { module: $m, name: $n, arity: $a, family: false, f: right!(root $f), #[cfg(test)] root: true }, )+
                ],
            };
        )+
        const CONTROL_FAMILIES: &[&BifFamily] = &[$(&$family),+];
    };
}

beamc_core::control_bif_families!(control_families, crate);

bif_family!("beamrt_bif_family_scope", SCOPE_FAMILY, "beamc_rt", None;
    "scope_start"/3 => root crate::scope::api::scope_start,
    "scope_stop"/1 => root crate::scope::api::scope_stop,
    "scope_info"/1 => root crate::scope::api::scope_info,
);

/// Module families in ABI order, followed by the dynamic NIF loader.
static MODULE_BIF_FAMILIES: [&BifFamily; 8] = [
    &RE_FAMILY,
    &ETS_FAMILY,
    &PRIM_FILE_FAMILY,
    &PRIM_BUFFER_FAMILY,
    &ZLIB_FAMILY,
    &ERTS_DEBUG_FAMILY,
    &SCOPE_FAMILY,
    &LOAD_NIF_FAMILY,
];

const _: () = {
    let specs = beamc_core::abi_names::bif_family::FAMILIES;
    assert!(specs.len() + 1 == MODULE_BIF_FAMILIES.len());
    assert!(same_name(specs[0].symbol, "beamrt_bif_family_re"));
    assert!(same_name(specs[1].symbol, "beamrt_bif_family_ets"));
    assert!(same_name(specs[2].symbol, "beamrt_bif_family_prim_file"));
    assert!(same_name(specs[3].symbol, "beamrt_bif_family_prim_buffer"));
    assert!(same_name(specs[4].symbol, "beamrt_bif_family_zlib"));
    assert!(same_name(specs[5].symbol, "beamrt_bif_family_erts_debug"));
    assert!(same_name(specs[6].symbol, "beamrt_bif_family_scope"));
    assert!(same_name(
        beamc_core::abi_names::bif_family::LOAD_NIF_FAMILY_SYMBOL,
        "beamrt_bif_family_load_nif"
    ));
    let mut i = 0;
    while i < MODULE_BIF_FAMILIES.len() {
        let family = MODULE_BIF_FAMILIES[i];
        if i < specs.len() {
            assert!(same_name(specs[i].module, family.module));
            assert!(specs[i].preloaded_nif == family.preloaded_nif.is_some());
        }
        let mut entry = 0;
        while entry < family.entries.len() {
            assert!(same_name(family.entries[entry].module, family.module));
            entry += 1;
        }
        i += 1;
    }
};

/// The names that a builtin has a right for each of, how it is given one, and which are the root
/// scope's alone.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) const ITEMS: &[(&str, Given, Items)] = &[
    ("erlang:process_flag/2", |h, item| vec![item, h.tuple(&[item])], PROCESS_FLAGS),
    ("erlang:process_flag/2", |h, item| vec![h.tuple(&[item, Eterm::NIL]), Eterm::TRUE], PROCESS_FLAGS_WITH),
    ("erts_internal:process_flag/3", |h, item| vec![h.pid(), item, Eterm::NIL], PROCESS_FLAGS_OF),
    ("erlang:system_info/1", |_, item| vec![item], SYSTEM_INFO),
    ("erlang:system_info/1", |h, item| vec![h.tuple(&[item, Eterm::NIL])], SYSTEM_INFO_OF),
];

/// The arguments with which a builtin is given a name.
#[cfg(all(test, not(target_arch = "wasm32")))]
type Given = fn(&mut crate::process::Proc, Eterm) -> Vec<Eterm>;

/// Every builtin there is, linked or not.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn every_entry() -> Vec<&'static BifEntry> {
    let families = MODULE_BIF_FAMILIES.iter().chain(CONTROL_FAMILIES).flat_map(|family| family.entries);
    BIFS.iter().filter(|entry| !entry.family).chain(families).collect()
}

/// Families linked so far (append-only, so registry indices stay valid).
#[cfg(not(feature = "all-bif-families"))]
static LINKED_FAMILIES: Mutex<Vec<&'static BifFamily>> = Mutex::new(Vec::new());

#[cfg(feature = "all-bif-families")]
static LINKED_FAMILIES: std::sync::LazyLock<Mutex<Vec<&'static BifFamily>>> =
    std::sync::LazyLock::new(|| Mutex::new([MODULE_BIF_FAMILIES.as_slice(), CONTROL_FAMILIES].concat()));

/// Links BIF families into the registry. Standalone executables link the families their
/// program descriptor lists before running any code; adding a family later rebuilds the
/// index and invalidates cached call resolutions.
pub fn link_bif_families(families: &[&'static BifFamily]) {
    link_bif_families_iter(families.iter().copied());
}

pub(crate) fn link_bif_families_iter(families: impl IntoIterator<Item = &'static BifFamily>) {
    let mut linked = LINKED_FAMILIES.lock().unwrap_or_else(|e| e.into_inner());
    let before = linked.len();
    for family in families {
        if !linked.iter().any(|f| core::ptr::eq(*f, family)) {
            linked.push(family);
        }
    }
    if linked.len() != before && !INDEX.load(Ordering::Acquire).is_null() {
        let index = Box::leak(Box::new(BifIndex::build(&linked, crate::certified::enabled())));
        // The previous index stays alive (leaked): concurrent readers may still hold it.
        INDEX.store(index, Ordering::Release);
        crate::exports::invalidate_call_cache();
    }
}

/// Links every BIF family this runtime defines: what a Rust embedder (or a test) that calls
/// BIFs by name without a compiled program descriptor wants.
pub fn link_all_bif_families() {
    link_bif_families(&MODULE_BIF_FAMILIES);
    link_bif_families(CONTROL_FAMILIES);
}

pub(crate) fn linked_bif_families() -> Vec<&'static BifFamily> {
    LINKED_FAMILIES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
}

/// Wasm-only BIFs for OTP library functions that native programs get from a NIF: the
/// `crypto` subset of [`crate::bif_crypto`] and [`crate::bif_mldsa`]. They follow [`BIFS`], which stays the same on
/// every target.
#[cfg(target_arch = "wasm32")]
static WASM_BIFS: &[BifEntry] = &[
    crypto_bif("hash", 2, crate::bif_crypto::hash),
    crypto_bif("hash_init", 1, crate::bif_crypto::hash_init),
    crypto_bif("hash_update", 2, crate::bif_crypto::hash_update),
    crypto_bif("hash_final", 1, crate::bif_crypto::hash_final),
    crypto_bif("mac", 4, crate::bif_crypto::mac),
    crypto_bif("hash_equals", 2, crate::bif_crypto::hash_equals),
    crypto_bif("strong_rand_bytes", 1, crate::bif_crypto::strong_rand_bytes),
    crypto_bif("exor", 2, crate::bif_crypto::exor),
    crypto_bif("generate_key", 2, crate::bif_mldsa::generate_key),
    crypto_bif("sign", 4, crate::bif_mldsa::sign),
    crypto_bif("verify", 5, crate::bif_mldsa::verify),
];
// The Wasm table only adds MFAs: an entry that shadowed a BIF would silently replace it.
#[cfg(target_arch = "wasm32")]
const _: () = {
    let mut i = 0;
    while i < WASM_BIFS.len() {
        let w = &WASM_BIFS[i];
        let mut j = 0;
        while j < BIFS.len() + i {
            let b = if j < BIFS.len() {
                &BIFS[j]
            } else {
                &WASM_BIFS[j - BIFS.len()]
            };
            let same = b.arity == w.arity && same_name(b.module, w.module);
            assert!(!(same && same_name(b.name, w.name)), "duplicate MFA in WASM_BIFS");
            j += 1;
        }
        i += 1;
    }
};
// The driver reports `crypto` calls outside this table from `WASM_CRYPTO_BIFS`: both name
// the same functions in the same order.
#[cfg(target_arch = "wasm32")]
const _: () = {
    let listed = &beamc_wasm_abi::WASM_CRYPTO_BIFS;
    assert!(
        WASM_BIFS.len() == listed.len(),
        "WASM_BIFS and WASM_CRYPTO_BIFS differ"
    );
    let mut i = 0;
    while i < listed.len() {
        let w = &WASM_BIFS[i];
        assert!(
            same_name(w.module, "crypto")
                && same_name(w.name, listed[i].0)
                && w.arity == listed[i].1,
            "WASM_BIFS and WASM_CRYPTO_BIFS differ"
        );
        i += 1;
    }
};
#[cfg(target_arch = "wasm32")]
const fn crypto_bif(name: &'static str, arity: u8, f: BifFn) -> BifEntry {
    BifEntry {
        module: "crypto",
        name,
        arity,
        family: false,
        f,
        #[cfg(test)]
        root: false,
    }
}
#[cfg(not(target_arch = "wasm32"))]
static WASM_BIFS: &[BifEntry] = &[];

/// Every registered BIF: [`BIFS`], the Wasm additions and the linked families.
pub fn registered() -> &'static [BifEntry] {
    &index().entries
}

macro_rules! bifs {
    (
        $( $m:literal : $n:literal / $a:literal => $right:ident $f:path ),*;
        $( $om:literal : $on:literal / $oa:literal => $or:ident $of:path ),* $(,)?
    ) => {
        pub static BIFS: &[BifEntry] = &[
            $( BifEntry { module: $m, name: $n, arity: $a, family: false, f: right!($right $f), #[cfg(test)] root: same_name(stringify!($right), "root") }, )*
            $( BifEntry { module: $om, name: $on, arity: $oa, family: false, f: right!($or $of), #[cfg(test)] root: same_name(stringify!($or), "root") }, )*
        ];
    };
}

beamc_core::closed_world_overrides! { bifs,
    "erlang":"+"/2 => any b_add, "erlang":"-"/2 => any b_sub, "erlang":"*"/2 => any b_mul, "erlang":"/"/2 => any b_fdiv,
    "erlang":"div"/2 => any b_div, "erlang":"rem"/2 => any b_rem, "erlang":"band"/2 => any b_band, "erlang":"bor"/2 => any b_bor,
    "erlang":"bxor"/2 => any b_bxor, "erlang":"bsl"/2 => any b_bsl, "erlang":"bsr"/2 => any b_bsr, "erlang":"bnot"/1 => any b_bnot,
    "erlang":"-"/1 => any b_neg, "erlang":"+"/1 => any b_plus1, "erlang":"abs"/1 => any b_abs, "erlang":"float"/1 => any b_float,
    "erlang":"trunc"/1 => any b_trunc, "erlang":"round"/1 => any b_round, "erlang":"ceil"/1 => any b_ceil, "erlang":"floor"/1 => any b_floor,
    "erlang":"max"/2 => any b_max, "erlang":"min"/2 => any b_min,
    "erlang":"=="/2 => any b_eq, "erlang":"/="/2 => any b_ne, "erlang":"=:="/2 => any b_eqx, "erlang":"=/="/2 => any b_nex,
    "erlang":"<"/2 => any b_lt, "erlang":">"/2 => any b_gt, "erlang":"=<"/2 => any b_le, "erlang":">="/2 => any b_ge,
    "erlang":"not"/1 => any b_not, "erlang":"and"/2 => any b_and, "erlang":"or"/2 => any b_or, "erlang":"xor"/2 => any b_xor,
    "erlang":"is_atom"/1 => any b_is_atom, "erlang":"is_binary"/1 => any b_is_binary, "erlang":"is_bitstring"/1 => any b_is_bitstring,
    "erlang":"is_boolean"/1 => any b_is_boolean, "erlang":"is_float"/1 => any b_is_float, "erlang":"is_function"/1 => any b_is_function,
    "erlang":"is_function"/2 => any b_is_function2, "erlang":"is_integer"/1 => any b_is_integer, "erlang":"is_list"/1 => any b_is_list,
    "erlang":"is_map"/1 => any b_is_map, "erlang":"is_number"/1 => any b_is_number, "erlang":"is_pid"/1 => any b_is_pid,
    "erlang":"is_port"/1 => any b_is_port, "erlang":"is_reference"/1 => any b_is_reference, "erlang":"is_tuple"/1 => any b_is_tuple,
    "erlang":"is_record"/1 => any b_is_record1, "erlang":"is_record"/2 => any b_is_record2, "erlang":"is_record"/3 => any b_is_record3,
    "erlang":"element"/2 => any b_element, "erlang":"setelement"/3 => any b_setelement, "erlang":"tuple_size"/1 => any b_tuple_size,
    "erlang":"size"/1 => any b_size, "erlang":"tuple_to_list"/1 => any b_tuple_to_list, "erlang":"list_to_tuple"/1 => any b_list_to_tuple,
    "erlang":"make_tuple"/2 => any b_make_tuple, "erlang":"append_element"/2 => any b_append_element,
    "erlang":"length"/1 => any b_length, "erlang":"hd"/1 => any b_hd, "erlang":"tl"/1 => any b_tl,
    "erlang":"++"/2 => any b_append, "erlang":"--"/2 => any b_subtract,
    "erlang":"append"/2 => any b_append, "erlang":"subtract"/2 => any b_subtract,
    "erlang":"atom_to_list"/1 => any b_atom_to_list, "erlang":"atom_to_binary"/1 => any b_atom_to_binary, "erlang":"atom_to_binary"/2 => any b_atom_to_binary,
    "erlang":"list_to_atom"/1 => any b_list_to_atom, "erlang":"list_to_existing_atom"/1 => any b_list_to_existing_atom,
    "erlang":"binary_to_atom"/1 => any b_binary_to_atom, "erlang":"binary_to_atom"/2 => any b_binary_to_atom,
    "erlang":"binary_to_existing_atom"/1 => any b_binary_to_existing_atom, "erlang":"binary_to_existing_atom"/2 => any b_binary_to_existing_atom,
    "erlang":"integer_to_list"/1 => any b_integer_to_list, "erlang":"integer_to_list"/2 => any b_integer_to_list,
    "erlang":"integer_to_binary"/1 => any b_integer_to_binary, "erlang":"integer_to_binary"/2 => any b_integer_to_binary,
    "erlang":"list_to_integer"/1 => any b_list_to_integer, "erlang":"list_to_integer"/2 => any b_list_to_integer,
    "erlang":"binary_to_integer"/1 => any b_binary_to_integer, "erlang":"binary_to_integer"/2 => any b_binary_to_integer,
    "erlang":"float_to_list"/1 => any crate::bif_apps::float_to_list, "erlang":"float_to_binary"/1 => any crate::bif_apps::float_to_binary,
    "erlang":"list_to_float"/1 => any b_list_to_float, "erlang":"binary_to_float"/1 => any b_binary_to_float,
    "erlang":"byte_size"/1 => any b_byte_size, "erlang":"bit_size"/1 => any b_bit_size,
    "erlang":"binary_to_list"/1 => any b_binary_to_list, "erlang":"binary_to_list"/3 => any b_binary_to_list,
    "binary":"list_to_bin"/1 => any b_list_to_binary,
    "erlang":"list_to_binary"/1 => any b_list_to_binary, "erlang":"iolist_to_binary"/1 => any b_iolist_to_binary,
    "erlang":"iolist_size"/1 => any crate::bulk::iolist_size, "erlang":"binary_part"/2 => any b_binary_part, "erlang":"binary_part"/3 => any b_binary_part,
    "erlang":"split_binary"/2 => any b_split_binary,
    "erlang":"map_size"/1 => any b_map_size, "erlang":"map_get"/2 => any b_map_get, "erlang":"is_map_key"/2 => any b_is_map_key,
    "erlang":"self"/0 => any b_self, "erlang":"node"/0 => any b_node0, "erlang":"node"/1 => any b_node1, "erlang":"make_ref"/0 => any b_make_ref,
    "erlang":"link"/1 => any b_link, "erlang":"unlink"/1 => any b_unlink, "erlang":"monitor"/2 => any b_monitor,
    "erlang":"demonitor"/1 => any b_demonitor, "erlang":"demonitor"/2 => any b_demonitor,
    "erlang":"exit"/1 => any b_exit1, "erlang":"exit"/2 => any b_exit2, "erlang":"error"/1 => any b_error, "erlang":"throw"/1 => any b_throw,
    "erlang":"process_flag"/2 => any b_process_flag, "erlang":"is_process_alive"/1 => any crate::process_request::is_process_alive_sync,
    "erlang":"register"/2 => any b_register, "erlang":"unregister"/1 => any b_unregister, "erlang":"whereis"/1 => any b_whereis,
    "erlang":"registered"/0 => any b_registered, "erlang":"processes"/0 => any b_processes,
    "erlang":"send"/2 => any b_send, "erlang":"send"/3 => any b_send, "erlang":"!"/2 => any b_send,
    "erlang":"alias"/0 => any b_alias, "erlang":"alias"/1 => any b_alias, "erlang":"unalias"/1 => any b_unalias,
    "erlang":"send_after"/3 => any b_send_after, "erlang":"start_timer"/3 => any b_start_timer,
    "erlang":"cancel_timer"/1 => any b_cancel_timer, "erlang":"read_timer"/1 => any b_read_timer,
    "erlang":"monotonic_time"/0 => any b_monotonic_time, "erlang":"monotonic_time"/1 => any b_monotonic_time,
    "erlang":"system_time"/0 => any b_system_time, "erlang":"system_time"/1 => any b_system_time, "os":"system_time"/1 => any b_system_time,
    "erlang":"timestamp"/0 => any b_timestamp, "erlang":"unique_integer"/0 => any b_unique_integer, "erlang":"unique_integer"/1 => any b_unique_integer,
    "erlang":"phash2"/1 => any crate::otp_hash::phash2, "erlang":"phash2"/2 => any crate::otp_hash::phash2,
    "erlang":"garbage_collect"/0 => any b_garbage_collect, "erlang":"yield"/0 => any b_yield,
    "erlang":"hibernate"/3 => any crate::exports::hibernate,
    "erlang":"process_info"/2 => any crate::process_request::process_info,
    "erlang":"put"/2 => any b_put, "erlang":"get"/1 => any b_get1, "erlang":"get"/0 => any b_get0, "erlang":"get_keys"/0 => any b_get_keys,
    "erlang":"erase"/1 => any b_erase1, "erlang":"erase"/0 => any b_erase0,
    "erlang":"open_port"/2 => root b_open_port, "erlang":"port_command"/2 => root b_port_command,
    "erlang":"port_command"/3 => root b_port_command, "erlang":"port_control"/3 => root b_port_control,
    "erlang":"port_info"/1 => root b_port_info, "erlang":"port_info"/2 => root b_port_info,
    "erlang":"port_close"/1 => root b_port_close, "erlang":"port_connect"/2 => root b_port_connect,
    "maps":"get"/2 => any b_maps_get, "maps":"get"/3 => any b_maps_get, "maps":"find"/2 => any b_maps_find, "maps":"is_key"/2 => any b_is_map_key,
    "maps":"put"/3 => any b_maps_put, "maps":"update"/3 => any b_maps_update, "maps":"remove"/2 => any b_maps_remove, "maps":"take"/2 => any b_maps_take,
    "maps":"keys"/1 => any b_maps_keys, "maps":"values"/1 => any b_maps_values, "maps":"to_list"/1 => any b_maps_to_list,
    "maps":"from_list"/1 => any b_maps_from_list, "maps":"new"/0 => any b_maps_new, "maps":"merge"/2 => any b_maps_merge, "maps":"size"/1 => any b_map_size,
    "lists":"reverse"/1 => any b_reverse1, "lists":"reverse"/2 => any b_reverse2, "lists":"member"/2 => any b_member,
    "lists":"keyfind"/3 => any b_keyfind, "lists":"keymember"/3 => any b_keymember, "lists":"keysearch"/3 => any b_keysearch,
    "records":"get"/2 => any b_records_get, "records":"get_module"/1 => any b_records_get_module, "records":"get_name"/1 => any b_records_get_name,
    "records":"is_exported"/1 => any b_records_is_exported, "records":"get_field_names"/1 => any b_records_get_field_names,
    "records":"update"/4 => any b_records_update, "records":"create"/4 => any b_records_create,
    "code":"coverage_support"/0 => root crate::code_reg::coverage_support,
    "code":"get_coverage_mode"/0 => root crate::code_reg::coverage_mode,
    "code":"get_coverage_mode"/1 => root crate::code_reg::coverage_mode,
    "code":"set_coverage_mode"/1 => root crate::code_reg::set_coverage_mode,
    "code":"get_coverage"/2 => root crate::code_reg::coverage_unavailable,
    "code":"reset_coverage"/1 => root crate::code_reg::coverage_unavailable,
    "code":"get_debug_info"/1 => root crate::code_reg::coverage_mode,
    "erlang":"loaded"/0 => root crate::code_reg::loaded,
    "erlang":"pre_loaded"/0 => root crate::code_reg::pre_loaded,
    "erts_internal":"beamfile_chunk"/2 => root crate::code_reg::beamfile_chunk,
    "erts_internal":"beamfile_module_md5"/1 => root crate::code_reg::beamfile_module_md5,
    "erlang":"nif_error"/1 => any b_nif_error, "erlang":"nif_error"/2 => any b_nif_error,
    "erlang":"display"/1 => root b_display, "os":"getenv"/1 => root b_os_getenv,
    "erlang":"halt"/0 => root b_halt, "erlang":"halt"/1 => root b_halt, "erlang":"halt"/2 => root b_halt,
    "erlang":"display_string"/1 => root b_display_string, "erlang":"display_string"/2 => root b_display_string,
    "erlang":"system_info"/1 => any b_system_info, "erlang":"memory"/0 => root b_memory0, "erlang":"memory"/1 => root b_memory1, "binary":"copy"/1 => any crate::bulk::binary_copy, "binary":"copy"/2 => any crate::bulk::binary_copy,
    "erlang":"raise"/3 => any b_raise,
    "erlang":"get_module_info"/1 => any b_get_module_info, "erlang":"get_module_info"/2 => any b_get_module_info,
    "erlang":"spawn"/1 => any crate::exports::b_spawn, "erlang":"spawn"/2 => any crate::exports::b_spawn,
    "erlang":"spawn"/3 => any crate::exports::b_spawn, "erlang":"spawn"/4 => any crate::exports::b_spawn,
    "erlang":"spawn_link"/1 => any crate::exports::b_spawn_link, "erlang":"spawn_link"/2 => any crate::exports::b_spawn_link,
    "erlang":"spawn_link"/3 => any crate::exports::b_spawn_link, "erlang":"spawn_link"/4 => any crate::exports::b_spawn_link,
    "erlang":"spawn_monitor"/1 => any crate::exports::b_spawn_monitor, "erlang":"spawn_monitor"/2 => any crate::exports::b_spawn_monitor,
    "erlang":"spawn_monitor"/3 => any crate::exports::b_spawn_monitor, "erlang":"spawn_monitor"/4 => any crate::exports::b_spawn_monitor,
    "erlang":"spawn_opt"/2 => any crate::exports::b_spawn_opt, "erlang":"spawn_opt"/3 => any crate::exports::b_spawn_opt,
    "erlang":"spawn_opt"/4 => any crate::exports::b_spawn_opt, "erlang":"spawn_opt"/5 => any crate::exports::b_spawn_opt,
    "erlang":"function_exported"/3 => any crate::exports::b_function_exported,
    // ---- Track 6D: runtime library BIFs (`bif_ext`) ----
    "erlang":"match_spec_test"/3 => root crate::bif_ext::erlang_match_spec_test,
    "erts_internal":"ets_lookup_binary_info"/2 => root crate::bif_ext::erts_internal_ets_lookup_binary_info,
    "erts_internal":"ets_raw_first"/1 => any crate::bif_ext::ets_first, "erts_internal":"ets_raw_next"/2 => any crate::bif_ext::ets_next,
    "erts_internal":"ets_super_user"/1 => root crate::bif_ext::erts_internal_ets_super_user,
    "persistent_term":"get"/1 => any crate::bif_ext::pt_get, "persistent_term":"get"/2 => any crate::bif_ext::pt_get,
    "persistent_term":"get"/0 => any crate::bif_ext::pt_get_all, "persistent_term":"put"/2 => any crate::bif_ext::pt_put, "persistent_term":"erase"/1 => any crate::bif_ext::pt_erase,
    "persistent_term":"info"/0 => any crate::bif_ext::pt_info, "atomics":"new"/2 => any crate::bif_ext::atomics_new, "atomics":"get"/2 => any crate::bif_ext::atomics_get,
    "atomics":"put"/3 => any crate::bif_ext::atomics_put, "atomics":"add"/3 => any crate::bif_ext::atomics_add, "atomics":"add_get"/3 => any crate::bif_ext::atomics_add_get,
    "atomics":"sub"/3 => any crate::bif_ext::atomics_sub, "atomics":"sub_get"/3 => any crate::bif_ext::atomics_sub_get, "atomics":"exchange"/3 => any crate::bif_ext::atomics_exchange,
    "atomics":"compare_exchange"/4 => any crate::bif_ext::atomics_compare_exchange, "atomics":"info"/1 => any crate::bif_ext::atomics_info,
    "erlang":"term_to_binary"/1 => any crate::bif_ext::term_to_binary,
    "erlang":"term_to_binary"/2 => any crate::bif_ext::term_to_binary, "erlang":"binary_to_term"/1 => any crate::bif_ext::binary_to_term, "erlang":"binary_to_term"/2 => any crate::bif_ext::binary_to_term,
    "erlang":"error"/2 => any b_error, "erlang":"error"/3 => any b_error, "erlang":"list_to_bitstring"/1 => any crate::bulk::list_to_bitstring,
    "binary":"split"/2 => any crate::bif_ext::binary_split, "binary":"split"/3 => any crate::bif_ext::binary_split, "binary":"match"/2 => any crate::bif_ext::binary_match, "binary":"compile_pattern"/1 => any crate::bif_ext::binary_compile_pattern,
    "erts_internal":"map_next"/3 => any crate::bif_ext::erts_internal_map_next, "erts_internal":"cmp_term"/2 => any crate::bif_ext::erts_internal_cmp_term,
    "binary":"match"/3 => any crate::bif_ext::binary_match, "binary":"matches"/2 => any crate::bif_ext::binary_matches, "binary":"matches"/3 => any crate::bif_ext::binary_matches,
    "binary":"replace"/3 => any crate::bif_ext::binary_replace, "binary":"replace"/4 => any crate::bif_ext::binary_replace, "binary":"part"/2 => any crate::bif_ext::binary_part,
    "binary":"part"/3 => any crate::bif_ext::binary_part, "binary":"at"/2 => any crate::bif_ext::binary_at, "binary":"first"/1 => any crate::bif_ext::binary_first,
    "binary":"last"/1 => any crate::bif_ext::binary_last, "binary":"longest_common_prefix"/1 => any crate::bif_ext::binary_longest_common_prefix, "binary":"longest_common_suffix"/1 => any crate::bif_ext::binary_longest_common_suffix,
    "binary":"encode_unsigned"/1 => any crate::bif_ext::binary_encode_unsigned, "binary":"encode_unsigned"/2 => any crate::bif_ext::binary_encode_unsigned, "binary":"decode_unsigned"/1 => any crate::bif_ext::binary_decode_unsigned,
    "binary":"decode_unsigned"/2 => any crate::bif_ext::binary_decode_unsigned, "binary":"bin_to_list"/1 => any crate::bif_ext::binary_bin_to_list, "binary":"bin_to_list"/2 => any crate::bif_ext::binary_bin_to_list,
    "binary":"bin_to_list"/3 => any crate::bif_ext::binary_bin_to_list, "os":"getenv"/0 => root crate::bif_ext::os_getenv0, "os":"getenv"/2 => root crate::bif_ext::os_getenv,
    "os":"putenv"/2 => root crate::bif_ext::os_putenv, "os":"unsetenv"/1 => root crate::bif_ext::os_unsetenv, "os":"getpid"/0 => root crate::bif_ext::os_getpid,
    "os":"type"/0 => any crate::bif_ext::os_type, "math":"floor"/1 => any crate::bif_ext::math_floor, "math":"ceil"/1 => any crate::bif_ext::math_ceil,
    "math":"exp"/1 => any crate::bif_ext::math_exp, "math":"sin"/1 => any crate::bif_ext::math_sin, "math":"cos"/1 => any crate::bif_ext::math_cos,
    "math":"tan"/1 => any crate::bif_ext::math_tan, "math":"asin"/1 => any crate::bif_ext::math_asin, "math":"acos"/1 => any crate::bif_ext::math_acos,
    "math":"atan"/1 => any crate::bif_ext::math_atan, "math":"sinh"/1 => any crate::bif_ext::math_sinh, "math":"cosh"/1 => any crate::bif_ext::math_cosh,
    "math":"tanh"/1 => any crate::bif_ext::math_tanh, "math":"asinh"/1 => any crate::bif_ext::math_asinh, "math":"acosh"/1 => any crate::bif_ext::math_acosh,
    "math":"atanh"/1 => any crate::bif_ext::math_atanh, "math":"erf"/1 => any crate::bif_ext::math_erf, "math":"erfc"/1 => any crate::bif_ext::math_erfc,
    "math":"log"/1 => any crate::bif_ext::math_log, "math":"log2"/1 => any crate::bif_ext::math_log2, "math":"log10"/1 => any crate::bif_ext::math_log10,
    "math":"sqrt"/1 => any crate::bif_ext::math_sqrt, "math":"pow"/2 => any crate::bif_ext::math_pow, "math":"atan2"/2 => any crate::bif_ext::math_atan2,
    "math":"fmod"/2 => any crate::bif_ext::math_fmod, "math":"pi"/0 => any crate::bif_ext::math_pi, "math":"tau"/0 => any crate::bif_ext::math_tau,
    "unicode":"characters_to_list"/1 => any crate::bif_ext::unicode_characters_to_list, "unicode":"characters_to_list"/2 => any crate::bif_ext::unicode_characters_to_list, "unicode":"characters_to_binary"/1 => any crate::bif_ext::unicode_characters_to_binary,
    "unicode":"characters_to_binary"/2 => any crate::bif_ext::unicode_characters_to_binary, "unicode":"characters_to_binary"/3 => any crate::bif_ext::unicode_characters_to_binary,
    "os":"system_time"/0 => any b_system_time, "os":"timestamp"/0 => any b_timestamp,
    // ---- Track 8A: `re` (pure-Rust regex), group leaders and the `user` I/O server ----
    // `re` is a BIF family (`RE_FAMILY`), linked only when the program needs it.
    "erlang":"group_leader"/0 => any crate::stdio::group_leader0, "erlang":"group_leader"/2 => any crate::process_request::group_leader_sync,
    "net_kernel":"dflag_unicode_io"/1 => any crate::stdio::dflag_unicode_io, "io":"printable_range"/0 => any crate::stdio::printable_range,
    // ---- Track 11A: BIFs popular apps need (`bif_apps`, `packet`) ----
    "erlang":"float_to_list"/2 => any crate::bif_apps::float_to_list, "erlang":"float_to_binary"/2 => any crate::bif_apps::float_to_binary,
    "erlang":"convert_time_unit"/3 => any crate::bif_apps::convert_time_unit,
    "erlang":"time_offset"/0 => any crate::bif_apps::time_offset, "erlang":"time_offset"/1 => any crate::bif_apps::time_offset,
    "erlang":"universaltime"/0 => any crate::bif_apps::universaltime, "erlang":"localtime"/0 => any crate::bif_apps::localtime,
    "erlang":"universaltime_to_localtime"/1 => any crate::bif_apps::universaltime_to_localtime,
    "erlang":"localtime_to_universaltime"/1 => any crate::bif_apps::localtime_to_universaltime,
    "erlang":"localtime_to_universaltime"/2 => any crate::bif_apps::localtime_to_universaltime,
    "erlang":"is_integer"/3 => any crate::bif_apps::is_integer3,
    "erlang":"delete_element"/2 => any crate::bif_apps::delete_element, "erlang":"insert_element"/3 => any crate::bif_apps::insert_element,
    "maps":"from_keys"/2 => any crate::bif_apps::maps_from_keys,
    "erlang":"bitstring_to_list"/1 => any crate::bif_apps::bitstring_to_list,
    "binary":"referenced_byte_size"/1 => any crate::bif_apps::referenced_byte_size,
    "erlang":"term_to_iovec"/1 => any crate::bif_apps::term_to_iovec, "erlang":"term_to_iovec"/2 => any crate::bif_apps::term_to_iovec,
    "erlang":"iolist_to_iovec"/1 => any b_iolist_to_iovec,
    "erlang":"external_size"/1 => any crate::bif_apps::external_size, "erlang":"external_size"/2 => any crate::bif_apps::external_size,
    "erlang":"md5"/1 => any crate::bif_apps::md5,
    "erlang":"md5_init"/0 => any crate::bif_apps::md5_init, "erlang":"md5_update"/2 => any crate::bif_apps::md5_update,
    "erlang":"md5_final"/1 => any crate::bif_apps::md5_final,
    "erlang":"crc32"/1 => any crate::bif_apps::crc32, "erlang":"crc32"/2 => any crate::bif_apps::crc32,
    "erlang":"adler32"/1 => any crate::bif_apps::adler32, "erlang":"adler32"/2 => any crate::bif_apps::adler32,
    "erlang":"crc32_combine"/3 => any crate::bif_apps::crc32_combine,
    "erlang":"adler32_combine"/3 => any crate::bif_apps::adler32_combine,
    "erlang":"is_builtin"/3 => any crate::bif_apps::is_builtin, "erlang":"bump_reductions"/1 => any crate::bif_apps::bump_reductions,
    "erlang":"now"/0 => any crate::bif_apps::now,
    "error_logger":"warning_map"/0 => any crate::bif_apps::warning_map,
    "persistent_term":"put_new"/2 => any crate::bif_ext::pt_put_new,
    "erts_internal":"erase_persistent_terms"/0 => root crate::bif_ext::pt_erase_all,
    "records":"get_definition"/2 => any crate::record::get_definition,
    "erlang":"module_loaded"/1 => any crate::code_reg::module_loaded, "erlang":"make_fun"/3 => any crate::bif_apps::make_fun,
    "erlang":"fun_info"/1 => any crate::bif_apps::fun_info, "erlang":"fun_info"/2 => any crate::bif_apps::fun_info,
    "erlang":"fun_info_mfa"/1 => any crate::bif_apps::fun_info_mfa, "erlang":"fun_to_list"/1 => any crate::bif_apps::fun_to_list,
    "erlang":"pid_to_list"/1 => any crate::bif_apps::pid_to_list, "erlang":"port_to_list"/1 => root crate::bif_apps::port_to_list,
    "erlang":"ref_to_list"/1 => any crate::bif_apps::ref_to_list, "erlang":"list_to_pid"/1 => root crate::bif_apps::list_to_pid,
    "erlang":"monitor"/3 => any crate::bif_apps::monitor3,
    "erlang":"cancel_timer"/2 => any crate::bif_apps::cancel_timer2, "erlang":"read_timer"/2 => any crate::bif_apps::read_timer2,
    "erlang":"send_after"/4 => any crate::bif_apps::send_after4, "erlang":"start_timer"/4 => any crate::bif_apps::start_timer4,
    "erlang":"monitor_node"/2 => root crate::bif_apps::monitor_node, "erlang":"monitor_node"/3 => root crate::bif_apps::monitor_node,
    "erlang":"decode_packet"/3 => root crate::packet::decode_packet,
    "erlang":"make_tuple"/3 => any b_make_tuple,
    "erlang":"link"/2 => any b_link, "erlang":"exit"/3 => any b_exit2,
    "erlang":"exit_signal"/2 => any b_exit_signal, "erlang":"exit_signal"/3 => any b_exit_signal,
    "erlang":"date"/0 => any crate::bif_apps::date, "erlang":"time"/0 => any crate::bif_apps::time,
    "erlang":"posixtime_to_universaltime"/1 => any crate::bif_apps::posixtime_to_universaltime,
    "erlang":"universaltime_to_posixtime"/1 => any crate::bif_apps::universaltime_to_posixtime,
    "os":"env"/0 => root crate::bif_ext::os_env, "os":"perf_counter"/0 => any b_monotonic_time,
    "os":"set_signal"/2 => root crate::os_signals::set_signal,
    "unicode":"bin_is_7bit"/1 => any crate::bif_apps::bin_is_7bit,
    "erts_internal":"open_port"/2 => root crate::port::internal_open_port,
    "erts_internal":"port_close"/1 => root crate::port::internal_close,
    "erts_internal":"port_connect"/2 => root crate::port::internal_connect,
    "erts_internal":"port_command"/3 => root crate::port::internal_command,
    "erts_internal":"port_call"/3 => root crate::port::internal_driver_request,
    "erts_internal":"port_control"/3 => root crate::port::internal_control,
    "erts_internal":"port_info"/1 => root crate::port::internal_info,
    "erts_internal":"port_info"/2 => root crate::port::internal_info,
    "erts_internal":"atomics_new"/2 => any crate::bif_ext::atomics_new_encoded,
    "erts_internal":"counters_new"/1 => any crate::bif_ext::counters_new_concurrent,
    "erts_internal":"counters_add"/3 => any crate::bif_ext::counters_add,
    "erts_internal":"counters_get"/2 => any crate::bif_ext::counters_get,
    "erts_internal":"counters_info"/1 => any crate::bif_ext::counters_info,
    "erts_internal":"counters_put"/3 => any crate::bif_ext::counters_put,
    "erts_internal":"binary_to_integer"/2 => any crate::bif_apps::binary_to_integer_small,
    "erts_internal":"garbage_collect"/1 => any internal_garbage_collect,
    "erts_internal":"time_unit"/0 => any crate::bif_apps::native_time_unit,
    "erts_internal":"perf_counter_unit"/0 => any crate::bif_apps::native_time_unit,
    "erts_internal":"term_to_string"/2 => any crate::bif_apps::term_to_string,
    "erts_internal":"term_type"/1 => root crate::bif_apps::term_type,
    "erts_internal":"map_to_tuple_keys"/1 => root crate::map::tuple_keys,
    "erts_internal":"map_hashmap_children"/1 => root crate::map::hashmap_children,
    "erts_internal":"request_system_task"/3 => any crate::process_request::request_system_task,
    "erts_internal":"request_system_task"/4 => any crate::process_request::request_system_task,
    "erts_internal":"dirty_process_handle_signals"/1 => root crate::process_request::dirty_process_handle_signals,
    "erts_internal":"system_check"/1 => root crate::scheduler_diag::system_check,
    "erts_internal":"scheduler_wall_time"/1 => root crate::scheduler_diag::set_wall_time,
    "erts_internal":"processes_next"/1 => root crate::scheduler::processes_next,
    "erts_internal":"no_aux_work_threads"/0 => root crate::scheduler::no_aux_work_threads,
    "erts_internal":"suspend_process"/2 => root crate::process_request::suspend_process,
    "erlang":"suspend_process"/1 => root b_suspend_process1,
    "erlang":"resume_process"/1 => root crate::process_request::resume_process,
    "erlang":"spawn_request"/1 => any crate::exports::erlang_spawn_request,
    "erlang":"spawn_request"/2 => any crate::exports::erlang_spawn_request,
    "erlang":"spawn_request"/3 => any crate::exports::erlang_spawn_request,
    "erlang":"spawn_request"/4 => any crate::exports::erlang_spawn_request,
    "erlang":"spawn_request"/5 => any crate::exports::erlang_spawn_request,
    "erlang":"spawn_request_abandon"/1 => any crate::exports::spawn_request_abandon,
    "erts_internal":"spawn_request"/4 => any crate::exports::spawn_request,
    "erts_internal":"spawn_system_process"/3 => root crate::exports::spawn_system_process,
    "erlang":"phash"/2 => any crate::otp_hash::phash,
    "erlang":"process_info"/1 => any crate::process_request::process_info,
    "erts_internal":"group_leader"/2 => any crate::process_request::group_leader,
    "erts_internal":"group_leader"/3 => any crate::process_request::group_leader,
    "erts_internal":"is_process_alive"/2 => any crate::process_request::is_process_alive,
    "erts_internal":"process_flag"/3 => any b_process_flag_of,
    "erts_internal":"process_display"/2 => root crate::process_request::process_display,
    "erts_internal":"is_system_process"/1 => root crate::scheduler::is_system_process,
    "erts_internal":"is_process_executing_dirty"/1 => root crate::scheduler::is_process_executing_dirty,
    "erts_internal":"list_to_integer"/2 => any crate::bif_apps::list_to_integer_prefix,
    "string":"list_to_float"/1 => any crate::bif_apps::list_to_float_prefix,
    "erlang":"list_to_port"/1 => root crate::bif_apps::list_to_port, "erlang":"list_to_ref"/1 => root crate::bif_apps::list_to_ref,
    "erlang":"ports"/0 => root crate::port::ports,
    "erlang":"port_get_data"/1 => root crate::port::get_data, "erlang":"port_set_data"/2 => root crate::port::set_data,
    // code:is_loaded/1 can return the file atom even when the program does not name it.
    "file":"native_name_encoding"/0 => any crate::prim_file::native_name_encoding,
    "erlang":"statistics"/1 => root crate::bif_apps::statistics, "erlang":"system_flag"/2 => root b_system_flag, "erlang":"get_keys"/1 => any b_get_keys1,
    "erts_internal":"mc_iterator"/1 => any crate::bif_apps::mc_iterator, "erts_internal":"mc_refill"/1 => any crate::bif_apps::mc_refill,

    "erl_ddll":"loaded_drivers"/0 => root crate::ddll::loaded_drivers,
    "erl_ddll":"info"/2 => root crate::ddll::info,
    "erl_ddll":"format_error_int"/1 => root crate::ddll::format_error,
    "erl_ddll":"monitor"/2 => root crate::ddll::monitor,
    "erl_ddll":"demonitor"/1 => root crate::ddll::demonitor,
    "erl_ddll":"try_load"/3 => root crate::ddll::try_load,
    "erl_ddll":"try_unload"/2 => root crate::ddll::try_unload,
    "erts_debug":"lcnt_control"/1 => root crate::closed_world_bifs::badarg,
    "erts_debug":"lcnt_control"/2 => root crate::closed_world_bifs::badarg,
    "erts_trace_cleaner":"send_trace_clean_signal"/1 => root crate::closed_world_bifs::notsup,
    "erl_debugger":"supported"/0 => root crate::closed_world_bifs::debugger_supported,
    "erl_debugger":"instrumentations"/0 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"toggle_instrumentations"/1 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"register"/1 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"unregister"/2 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"whereis"/0 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"breakpoint"/3 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"breakpoints"/1 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"breakpoints"/3 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"stack_frames"/2 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"peek_stack_frame_slot"/4 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"xregs_count"/1 => root crate::closed_world_bifs::debugger_disabled,
    "erl_debugger":"peek_xreg"/3 => root crate::closed_world_bifs::debugger_disabled,
    "erlang":"check_old_code"/1 => root crate::closed_world_bifs::no_old_code,
    "erlang":"has_prepared_code_on_load"/1 => root crate::on_load::has_prepared,
    "erlang":"call_on_load_function"/1 => root crate::on_load::call,
    "erlang":"finish_after_on_load"/2 => root crate::on_load::finish,
    "erlang":"delete_module"/1 => root crate::closed_world_bifs::no_old_code,
    "erlang":"finish_loading"/1 => root crate::closed_world_bifs::finish_loading,
    "erts_internal":"prepare_loading"/2 => root crate::closed_world_bifs::prepare_loading,
    "erts_internal":"purge_module"/2 => root crate::closed_world_bifs::notsup,
    "erts_internal":"check_process_code"/1 => root crate::closed_world_bifs::no_old_code,
    "erts_internal":"check_dirty_process_code"/2 => root crate::closed_world_bifs::notsup,
    "erts_internal":"gather_alloc_histograms"/1 => root crate::closed_world_bifs::notsup,
    "erts_internal":"gather_carrier_info"/1 => root crate::closed_world_bifs::notsup,
    "erts_internal":"notify_breakpoint_hit"/3 => root crate::closed_world_bifs::debugger_disabled,
    "erts_literal_area_collector":"release_area_switch"/0 => root crate::closed_world_bifs::notsup,
    "erts_literal_area_collector":"send_copy_request"/3 => root crate::closed_world_bifs::notsup,
}

/// Read-only open-addressing table. Each probe loads a full MFA and its BIF
/// index in one word. The upper bits encode the index plus one (zero is empty).
struct BifIndex {
    shift: u32,
    slots: Box<[u64]>,
    entries: Box<[BifEntry]>,
    direct_families: Box<[Option<usize>]>,
    /// The registry entries a gated index replaced by [`gated_bif`] whose name has an
    /// argument row (`certified::ARG_ADMITTED`): run by [`gated_call`] for admitted arguments.
    arg_gated: Box<[BifEntry]>,
}

impl BifIndex {
    const ATOM_BITS: u32 = usize::BITS - (atom::MAX_ATOMS - 1).leading_zeros();
    const KEY_BITS: u32 = 2 * Self::ATOM_BITS + u8::BITS;
    const KEY_MASK: u64 = (1 << Self::KEY_BITS) - 1;

    #[inline]
    fn key(m: u32, f: u32, a: u8) -> u64 {
        u64::from(f) | (u64::from(m) << Self::ATOM_BITS) | (u64::from(a) << (2 * Self::ATOM_BITS))
    }

    #[inline]
    fn hash(key: u64, shift: u32) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> shift) as usize
    }

    /// `gated`: the index of a certified image, where every entry the admitted list does not
    /// hold runs [`gated_bif`] instead (R-RT-BIF-GATE). Its MFA stays, so it resolves as
    /// before and the instance ends naming it.
    fn build(families: &[&'static BifFamily], gated: bool) -> BifIndex {
        let mut arg_gated: Vec<BifEntry> = Vec::new();
        let entries: Box<[BifEntry]> = BIFS
            .iter()
            .chain(WASM_BIFS)
            .chain(families.iter().flat_map(|f| f.entries))
            .map(|&entry| {
                if gated && !crate::certified::admitted(entry.module, entry.name, entry.arity.into()) {
                    if crate::certified::arg_rows(entry.module, entry.name, entry.arity.into()).next().is_some() {
                        arg_gated.push(entry);
                    }
                    BifEntry { f: GATED_BIF, ..entry }
                } else {
                    entry
                }
            })
            .collect();
        assert!(entries.len() as u64 <= u64::MAX >> BifIndex::KEY_BITS);
        let n = (entries.len() * 2).next_power_of_two().max(16);
        let shift = u64::BITS - n.ilog2();
        let mut slots = vec![0u64; n].into_boxed_slice();
        for (i, b) in entries.iter().enumerate() {
            let key = Self::key(atom::intern(b.module), atom::intern(b.name), b.arity);
            let mut h = Self::hash(key, shift);
            loop {
                let s = &mut slots[h];
                if *s == 0 || *s & Self::KEY_MASK == key {
                    *s = key | (((i + 1) as u64) << Self::KEY_BITS);
                    break; // a later registration of the same MFA wins
                }
                h = (h + 1) & (n - 1);
            }
        }
        let mut index = BifIndex {
            shift,
            slots,
            entries,
            direct_families: Box::new([]),
            arg_gated: arg_gated.into_boxed_slice(),
        };
        index.direct_families = DIRECT_BIFS
            .iter()
            .map(|slot| {
                if !slot.family {
                    return None;
                }
                // Do not intern the name of an unlinked family.
                let module = atom::lookup(slot.module)?;
                let name = atom::lookup(slot.name)?;
                index.get(Self::key(module, name, slot.arity))
            })
            .collect();
        index
    }

    #[inline]
    fn get(&self, key: u64) -> Option<usize> {
        let mut h = Self::hash(key, self.shift);
        let mask = self.slots.len() - 1;
        loop {
            let slot = self.slots[h];
            if slot == 0 {
                return None;
            }
            if slot & Self::KEY_MASK == key {
                return Some((slot >> Self::KEY_BITS) as usize - 1);
            }
            h = (h + 1) & mask;
        }
    }
}

// Read by every dynamic / BIF call: alone on its cache lines (it used to share one with
// the ETS registry lock, written by every `ets:new/2` / `delete/1`).
static INDEX: crate::pad::CachePadded<AtomicPtr<BifIndex>> =
    crate::pad::CachePadded::new(AtomicPtr::new(core::ptr::null_mut()));

#[inline]
fn index() -> &'static BifIndex {
    let index = INDEX.load(Ordering::Acquire);
    if index.is_null() {
        return build_index();
    }
    // SAFETY: published indices are leaked, never freed.
    unsafe { &*index }
}

#[cold]
fn build_index() -> &'static BifIndex {
    let linked = LINKED_FAMILIES.lock().unwrap_or_else(|e| e.into_inner());
    let current = INDEX.load(Ordering::Acquire);
    if !current.is_null() {
        // SAFETY: as above.
        return unsafe { &*current };
    }
    let index: &'static BifIndex =
        Box::leak(Box::new(BifIndex::build(&linked, crate::certified::enabled())));
    INDEX.store(index as *const BifIndex as *mut BifIndex, Ordering::Release);
    index
}

/// The names of the registered builtins, of their modules and of what [`by_item!`] tells apart.
pub(crate) fn names() -> impl Iterator<Item = &'static str> {
    let items = [PROCESS_FLAGS, PROCESS_FLAGS_WITH, PROCESS_FLAGS_OF, SYSTEM_INFO, SYSTEM_INFO_OF];
    let builtins = index().entries.iter().flat_map(|b| [b.module, b.name]);
    builtins.chain(items.into_iter().flatten().map(|&(name, _)| name))
}

/// Rebuilds a built index (a certified image's, gated: `certified::enable`). An index not
/// built yet is built gated when it is first read.
pub(crate) fn rebuild_index() {
    let linked = LINKED_FAMILIES.lock().unwrap_or_else(|e| e.into_inner());
    if !INDEX.load(Ordering::Acquire).is_null() {
        let index = Box::leak(Box::new(BifIndex::build(&linked, crate::certified::enabled())));
        // The previous index stays alive (leaked): concurrent readers may still hold it.
        INDEX.store(index, Ordering::Release);
        crate::exports::invalidate_call_cache();
    }
}

/// A gated entry reached [`call_entry`]: the call runs when an argument row admits `args`
/// (`certified::admitted_call`; the registry's function of that MFA, the last registration as in
/// the index), and ends the instance otherwise, as before any argument rows (R-RT-BIF-GATE).
#[cold]
#[inline(never)]
fn gated_call(p: &mut Process, b: &BifEntry, args: &[Eterm]) -> BifResult {
    // `b` is gated, so its name is not admitted: only its argument row (keyed by `b`'s own arity)
    // can let the call run.
    let caller = p.pid();
    if crate::certified::arg_rows(b.module, b.name, b.arity.into()).any(|r| crate::certified::row_admits(r, caller, args)) {
        let real = index()
            .arg_gated
            .iter()
            .rev()
            .find(|e| (e.module, e.name, e.arity) == (b.module, b.name, b.arity));
        if let Some(real) = real {
            return (real.f)(p, args);
        }
    }
    crate::fatal::gated("builtin", b.module, b.name, Some(b.arity.into()))
}

/// The stand-in of a builtin a certified image does not admit by name: [`call_entry`], its only
/// caller, runs it for arguments an argument row admits ([`gated_call`]) and otherwise ends the
/// instance before anything else happens.
#[inline(never)]
fn gated_bif(_: &mut Process, _: &[Eterm]) -> BifResult {
    Err(Exc { class: EXC_GATED, reason: Eterm::NIL })
}

/// Single canonical function pointer for [`gated_bif`] so identity checks in tests do not
/// observe distinct codegen-unit copies under optimization.
static GATED_BIF: BifFn = gated_bif;

/// A dynamic call `m:f(Args)` of compiled code runs the builtin `idx` it names: in a certified image, when
/// the builtin is admitted by name (not by an argument row) and `m` and `f` are in the linked atom table.
/// The model knows no name for an atom outside it and answers `undef` (`MachEv.Prog.atomName`).
pub(crate) fn runs_by_name(idx: usize, m: Eterm, f: Eterm) -> bool {
    !crate::certified::enabled()
        || (index().entries[idx].f as usize != GATED_BIF as usize
            && atom::is_linked(m.atom_id())
            && atom::is_linked(f.atom_id()))
}

/// Ends a certified instance at the builtin `idx` unless [`runs_by_name`]
/// (`exports::resolve_mfa_by_name`, R-RT-BIF-GATE).
pub(crate) fn gate_by_name(idx: usize, m: Eterm, f: Eterm) {
    if !runs_by_name(idx, m, f) {
        let b = &index().entries[idx];
        crate::fatal::gated("builtin", b.module, b.name, Some(b.arity.into()));
    }
}

/// BIF index for `{M, F, A}` (atoms), used by compiled code through `beamrt_call_bif`.
#[inline]
pub fn lookup(m: Eterm, f: Eterm, arity: usize) -> Option<usize> {
    if !m.is_atom() || !f.is_atom() {
        return None;
    }
    lookup_atoms(m.atom_id(), f.atom_id(), arity)
}

#[inline]
pub(crate) fn lookup_atoms(m: u32, f: u32, arity: usize) -> Option<usize> {
    if arity > 255 || (m | f) as u64 >= 1 << BifIndex::ATOM_BITS {
        return None;
    }
    index().get(BifIndex::key(m, f, arity as u8))
}

/// Resolves each static ABI entry against the ordinary registry at build time.
/// Stored by value so direct BIF calls read `(arity, f)` in one cache line.
pub(crate) static DIRECT_BIFS: [BifEntry; beamc_core::abi_names::direct_bif::MFAS.len()] = {
    let specs = beamc_core::abi_names::direct_bif::MFAS;
    let mut entries = [BIFS[0]; beamc_core::abi_names::direct_bif::MFAS.len()];
    let mut i = 0;
    while i < specs.len() {
        let (module, name, arity) = specs[i];
        let mut found = None;
        let mut j = 0;
        while j < BIFS.len() {
            let entry = BIFS[j];
            if entry.arity == arity && same_name(entry.module, module) && same_name(entry.name, name)
            {
                assert!(found.is_none(), "duplicate direct BIF in registry");
                found = Some(entry);
            }
            j += 1;
        }
        entries[i] = match found {
            Some(entry) => entry,
            None => {
                assert!(is_family_module(module), "direct BIF missing from registry");
                BifEntry {
                    module,
                    name,
                    arity,
                    family: true,
                    f: family_not_linked,
                    #[cfg(test)]
                    root: false,
                }
            }
        };
        i += 1;
    }
    entries
};

const fn is_family_module(module: &str) -> bool {
    let specs = beamc_core::abi_names::bif_family::FAMILIES;
    let mut i = 0;
    while i < specs.len() {
        if same_name(specs[i].module, module) {
            return true;
        }
        i += 1;
    }
    false
}

const fn same_name(a: &str, b: &str) -> bool {
    let a = a.as_bytes();
    let b = b.as_bytes();
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Calls BIF `idx` once (may return a trap request).
pub fn call(p: &mut Process, idx: usize, args: &[Eterm]) -> BifResult {
    call_entry(p, &index().entries[idx], args)
}

/// The registry entry behind a direct-call slot of a family BIF. A direct call names its
/// module, so a program making one links the family; the slot's own function (`undef`)
/// only runs if it was not.
#[inline]
pub(crate) fn resolve_family_direct(id: usize, slot: &'static BifEntry) -> &'static BifEntry {
    let index = index();
    match index.direct_families[id] {
        Some(idx) => &index.entries[idx],
        None => slot,
    }
}

fn family_not_linked(_: &mut Process, _: &[Eterm]) -> BifResult {
    Err(Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)))
}

#[cold]
fn record_call_history(p: &mut Process, b: &BifEntry) {
    if let Some(history) = p.call_history.as_mut() {
        if history.calls.len() == history.size {
            history.calls.pop_front();
        }
        history.calls.push_back((b.module, b.name, b.arity));
    }
}

#[inline]
pub(crate) fn call_entry(p: &mut Process, b: &BifEntry, args: &[Eterm]) -> BifResult {
    if p.call_history.is_some() {
        record_call_history(p, b);
    }
    charge(p, 1);
    #[cfg(all(test, not(target_arch = "wasm32")))]
    crate::rt_calls::happened(p.id, || crate::rt_calls::Event::Builtin(format!("{}:{}/{}", b.module, b.name, b.arity)));
    let mut result = (b.f)(p, args);
    if let Err(e) = &result {
        if e.class == EXC_GATED {
            result = gated_call(p, b, args);
        }
    }
    // A BIF that returns (or raises) has taken its continuation: none stays pending past a
    // call that does not trap or wait (`Process::put_trap`).
    debug_assert!(
        p.trap.is_none()
            || crate::scope::current().is_ending()
            || matches!(&result, Err(e) if e.is_trap() || e.class == EXC_WAIT || e.class == EXC_HIBERNATE),
        "{}:{}/{} returned with a BIF continuation pending",
        b.module,
        b.name,
        b.arity
    );
    // What the certified build proves of an admitted builtin takes its row's word for this.
    debug_assert!(
        !matches!(&result, Err(e) if e.is_trap())
            || !beamc_core::mach_verify::linear::table::ADMITTED
                .iter()
                .any(|row| !row.suspends() && (row.module, row.function, row.arity) == (b.module, b.name, b.arity.into())),
        "{}:{}/{} gave up the turn, and its row in ADMITTED says that it does not",
        b.module,
        b.name,
        b.arity
    );
    result
}

/// Calls a BIF by name from a Rust-native process, yielding through traps.
#[cfg(not(target_arch = "wasm32"))]
pub fn call_by_name(h: &mut Proc, m: &str, f: &str, args: &[Eterm]) -> BifResult {
    let idx = lookup(atom::atom(m), atom::atom(f), args.len())
        .ok_or_else(|| Exc::error(Eterm::from_atom(abi::ATOM_UNDEF)))?;
    loop {
        match call(h.process(), idx, args) {
            Err(e) if e.is_trap() => h.yield_now(),
            Err(e) if e.class == EXC_WAIT => h.wait_bif(),
            r => return r,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// APPLY-NO-NIF (`R-RT-ApplyMfaPacked`, E's P1 on #1926): every family named `erlang` carries
    /// no NIF library (`preloaded_nif = None`), so `nif::builtin_library("erlang")` is `None` and a
    /// certified `load_nif("erlang", …)` ends at `fatal::gated`. Covers every family beamrt defines
    /// (the module families and the `control_families!` ones), not only the first `find` reaches.
    #[test]
    fn no_erlang_family_carries_a_nif_library() {
        let all: Vec<&BifFamily> = [MODULE_BIF_FAMILIES.as_slice(), CONTROL_FAMILIES].concat();
        let erlang: Vec<&&BifFamily> = all.iter().filter(|f| f.module == "erlang").collect();
        assert!(!erlang.is_empty());
        for f in erlang {
            assert!(f.preloaded_nif.is_none(), "an erlang family carries a NIF library");
        }
    }

    #[test]
    fn continuation_ids_are_distinct() {
        let mut ids = CONTINUATION_IDS.to_vec();
        ids.sort_unstable();
        let n = ids.len();
        ids.dedup();
        assert_eq!(ids.len(), n, "two continuation ids are equal");
    }

    /// Every MFA is registered once: with a duplicate, the later entry silently wins.
    #[test]
    fn bif_index_has_no_duplicate_mfa() {
        let families: Vec<&'static BifFamily> = MODULE_BIF_FAMILIES
            .iter()
            .chain(CONTROL_FAMILIES)
            .copied()
            .collect();
        let index = BifIndex::build(&families, false);
        let mut seen = std::collections::HashMap::new();
        for (i, b) in index.entries.iter().enumerate() {
            let key = (b.module, b.name, b.arity);
            if let Some(first) = seen.insert(key, i) {
                let (m, f, a) = key;
                panic!("{m}:{f}/{a} is registered twice (entries {first} and {i})");
            }
            let id = |name| atom::intern(name);
            let key = BifIndex::key(id(b.module), id(b.name), b.arity);
            assert_eq!(index.get(key), Some(i), "{}:{}/{}", b.module, b.name, b.arity);
        }
    }

    /// R-RT-BIF-GATE: a gated index admits exactly `ADMITTED` among the registered BIFs
    /// (the rest run `gated_bif`, their MFAs kept); an ungated one is the registry as it is.
    /// The core direct-call slots admitted are exactly `ADMITTED` among them.
    #[test]
    fn a_certified_index_admits_exactly_f0_builtins() {
        let families: Vec<&'static BifFamily> =
            MODULE_BIF_FAMILIES.iter().chain(CONTROL_FAMILIES).copied().collect();
        let plain = BifIndex::build(&families, false);
        let gated = BifIndex::build(&families, true);
        assert_eq!(plain.entries.len(), gated.entries.len());
        let f0: Vec<(&str, &str, usize)> = beamc_core::mach_verify::linear::table::ADMITTED
            .iter()
            .map(|e| (e.module, e.function, e.arity))
            .collect();
        let mut admitted = Vec::new();
        for (p, g) in plain.entries.iter().zip(gated.entries.iter()) {
            assert_eq!((p.module, p.name, p.arity), (g.module, g.name, g.arity));
            assert!(p.f as usize != GATED_BIF as usize, "an ungated entry is gated");
            if g.f as usize == GATED_BIF as usize {
                assert!(!f0.contains(&(g.module, g.name, g.arity.into())));
            } else {
                assert_eq!(p.f as usize, g.f as usize);
                admitted.push((g.module, g.name, usize::from(g.arity)));
            }
        }
        admitted.sort_unstable();
        admitted.dedup();
        // The gated entries with an argument row keep their registry function for
        // `gated_call`; an ungated index needs none.
        assert!(plain.arg_gated.is_empty());
        let mut arg_rows: Vec<_> = gated.arg_gated.iter().map(|e| (e.module, e.name, usize::from(e.arity))).collect();
        arg_rows.sort_unstable();
        arg_rows.dedup();
        let mut expected_rows: Vec<_> = crate::certified::ARG_ADMITTED
            .iter()
            .map(|r| (r.module, r.function, r.arity))
            .filter(|&(m, f, a)| plain.entries.iter().any(|b| (b.module, b.name, usize::from(b.arity)) == (m, f, a)))
            .collect();
        expected_rows.sort_unstable();
        // One kept entry per builtin, however many argument rows it has.
        expected_rows.dedup();
        assert_eq!(arg_rows, expected_rows);
        for e in gated.arg_gated.iter() {
            assert!(e.f as usize != GATED_BIF as usize);
        }
        let mut expected: Vec<_> = f0
            .iter()
            .copied()
            .filter(|&(m, f, a)| plain.entries.iter().any(|b| (b.module, b.name, usize::from(b.arity)) == (m, f, a)))
            .collect();
        expected.sort_unstable();
        assert_eq!(admitted, expected);
        let mut direct: Vec<_> = DIRECT_BIFS
            .iter()
            .filter(|s| !s.family && crate::certified::admitted(s.module, s.name, s.arity.into()))
            .map(|s| (s.module, s.name, usize::from(s.arity)))
            .collect();
        let mut expected_direct: Vec<_> = f0
            .iter()
            .copied()
            .filter(|&(m, f, a)| DIRECT_BIFS.iter().any(|s| !s.family && (s.module, s.name, usize::from(s.arity)) == (m, f, a)))
            .collect();
        direct.sort_unstable();
        expected_direct.sort_unstable();
        assert_eq!(direct, expected_direct);
    }

    #[test]
    fn erl_integer_to_usize_never_wraps() {
        let value = (1i64 << 32) + 1;
        let term = Eterm::small(value);
        assert_eq!(as_usize(term), usize::try_from(value).map_err(|_| Exc::badarg()));
        assert_eq!(as_usize(Eterm::small(-1)), Err(Exc::badarg()));
        let mut process = Process::new(
            1,
            crate::process::Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let tuple = heap::make_tuple(&mut process, &[Eterm::OK]);
        assert_eq!(b_element(&mut process, &[term, tuple]), Err(Exc::badarg()));
        let empty = heap::make_binary(&mut process, &[]);
        let n = Eterm::small(1i64 << 40);
        if usize::BITS == 32 {
            assert_eq!(crate::bulk::binary_copy(&mut process, &[empty, n]), Err(Exc::badarg()));
        } else {
            let result = crate::bulk::binary_copy(&mut process, &[empty, n]).unwrap();
            assert_eq!(crate::binary::as_bytes(result), Some(&[][..]));
        }
        let data = heap::make_binary(&mut process, &[0; 32]);
        let max_small = Eterm::small(i64::MAX >> abi::SMALL_SHIFT);
        let exc = crate::bulk::binary_copy(&mut process, &[data, max_small]).unwrap_err();
        assert_eq!(
            exc,
            if usize::BITS == 32 { Exc::badarg() } else { Exc::system_limit() }
        );
    }

    #[test]
    fn bif_index_matches_all_registry_entries() {
        link_all_bif_families();
        for (i, entry) in registered().iter().enumerate() {
            let m = atom::atom(entry.module);
            let f = atom::atom(entry.name);
            let index = lookup(m, f, entry.arity as usize).expect("registered MFA");
            assert!(index >= i);
            let found = &registered()[index];
            assert_eq!(
                (found.module, found.name, found.arity),
                (entry.module, entry.name, entry.arity)
            );
        }
        assert_eq!(
            lookup(crate::atom!("erlang"), crate::atom!("length"), 256),
            None
        );
        assert_eq!(
            lookup(Eterm::from_atom(u32::MAX), crate::atom!("length"), 1),
            None
        );
    }

    #[test]
    fn families_extend_the_registry_and_back_direct_calls() {
        link_all_bif_families();
        let re_run = lookup(crate::atom!("re"), atom::atom("run"), 2).expect("re:run/2");
        assert_eq!(registered()[re_run].module, "re");
        assert!(re_run >= BIFS.len(), "families follow the core registry");
        // Core BIFs keep their indices; linking again changes nothing.
        let length = lookup(crate::atom!("erlang"), crate::atom!("length"), 1).unwrap();
        link_all_bif_families();
        assert_eq!(
            lookup(crate::atom!("erlang"), crate::atom!("length"), 1),
            Some(length)
        );
        // Direct-call slots of family BIFs dispatch through the registry.
        for (id, &(module, name, arity)) in
            beamc_core::abi_names::direct_bif::MFAS.iter().enumerate()
        {
            let entry = &DIRECT_BIFS[id];
            assert_eq!((entry.module, entry.name, entry.arity), (module, name, arity));
            assert_eq!(entry.family, is_family_module(module));
            if entry.family {
                let resolved = resolve_family_direct(id, entry);
                assert!(!resolved.family);
                assert_eq!(
                    (resolved.module, resolved.name, resolved.arity),
                    (module, name, arity)
                );
            }
        }
    }

    /// The errors of OTP 29.1.2 for what is too long, malformed or both.
    #[test]
    fn what_is_wrong_with_an_atom_is_what_comes_first() {
        let guard = crate::scheduler::TestProcGuard::register(990_904);
        let p = unsafe { guard.cell.proc_mut() };
        let (badarg, limit) = (Exc::badarg(), Exc::system_limit());
        let a = |n: usize| vec![i64::from(b'a'); n];
        let x = crate::atom!("true");
        for (chars, tail, expected) in [
            (a(255), Eterm::NIL, None),
            (vec![0x1f600; 255], Eterm::NIL, None),
            (a(256), Eterm::NIL, Some(limit)),
            (a(254), x, Some(badarg)),
            (a(255), x, Some(badarg)),
            (a(256), x, Some(limit)),
            ([a(254), vec![-1]].concat(), Eterm::NIL, Some(badarg)),
            ([a(254), vec![0xd800], a(50)].concat(), Eterm::NIL, Some(badarg)),
            ([a(255), vec![0xd800]].concat(), Eterm::NIL, Some(limit)),
            ([a(255), vec![0x11_0000]].concat(), x, Some(limit)),
        ] {
            let cells: Vec<_> = chars.iter().map(|&c| Eterm::small(c)).collect();
            let list = heap::make_list_with_tail(p, &cells, tail);
            assert_eq!(b_list_to_atom(p, &[list]).err(), expected, "{} characters, then {tail:?}", chars.len());
            if expected.is_some() {
                assert_eq!(b_list_to_existing_atom(p, &[list]), Err(badarg));
            }
        }
        let b = |n: usize| vec![b'a'; n];
        let wide = |n: usize| "\u{4e2d}".repeat(n).into_bytes();
        for (bytes, utf8, latin1) in [
            (b(255), None, None),
            (b(256), Some(limit), Some(limit)),
            ([b(254), vec![255]].concat(), Some(badarg), None),
            ([b(255), vec![255]].concat(), Some(limit), Some(limit)),
            ([b(100), vec![255], b(800)].concat(), Some(badarg), Some(limit)),
            ([vec![255], b(2000)].concat(), Some(limit), Some(limit)),
            (wide(255), None, Some(limit)),
            (wide(256), Some(limit), Some(limit)),
            ([wide(255), vec![0xe4]].concat(), Some(limit), Some(limit)),
        ] {
            let binary = heap::make_binary(p, &bytes);
            for (encoding, expected) in [("utf8", utf8), ("latin1", latin1)] {
                let encoding = crate::atom::atom(encoding);
                assert_eq!(b_binary_to_atom(p, &[binary, encoding]).err(), expected, "{} bytes, {encoding:?}", bytes.len());
                if expected.is_some() {
                    assert_eq!(b_binary_to_existing_atom(p, &[binary, encoding]), Err(badarg));
                }
            }
        }
    }

    /// What is read in turns is the float that Rust reads at once, whatever the text is.
    #[test]
    fn a_long_float_is_the_one_a_short_text_would_be() {
        let guard = crate::scheduler::TestProcGuard::register(990_905);
        let p = unsafe { guard.cell.proc_mut() };
        let mut texts: Vec<String> = [
            "1.5", "+1.5", "-1.5", "-0.0", "0.0e9", "1.5E3", "1.5e+3", "1.5e-3", "1.5e", "1.5e+", "1.", ".5", "", "-", "1.e3", "1,5", "1e5",
            "1.5.5", "1.5e3.0", " 1.5", "1.5 ", "--1.5", "inf", "1.5e400", "1.5e-400", "1.5e99999999999999999999999", "0.0e99999999999999999999999",
            "9007199254740993.0", "1.7976931348623157e308", "1.7976931348623159e308", "5.0e-324", "2.4e-324", "123456789.987654321e-20",
        ]
        .map(String::from)
        .into();
        for n in [70, 799, 800, 801, 5000] {
            let (zeros, ones) = ("0".repeat(n), "1".repeat(n));
            texts.extend([
                format!("{zeros}1.5"), format!("1.5{zeros}"), format!("1.5{zeros}x"), format!("0.{zeros}15e{n}"), format!("{ones}.5"),
                format!("{ones}.5e-{n}"), format!("1.5e{zeros}2"), format!("1{zeros}.0e-{n}"), format!("-{ones}{zeros}.{ones}e-{}", 2 * n),
                // Halfway between two floats, and a little more.
                format!("9007199254740993.{zeros}"), format!("9007199254740993.{zeros}1"),
            ]);
        }
        for text in texts {
            let expected = parse_float_text(&text).map(f64::to_bits);
            let bytes = heap::make_binary(p, text.as_bytes());
            let list = heap::make_charlist(p, &text);
            type Next = fn(&mut FloatScan) -> Result<Option<u8>, Exc>;
            let ways: [(Eterm, Next); 2] = [(bytes, next_of_binary), (list, next_of_list)];
            for (term, next) in ways {
                let read = loop {
                    p.ctx.reds_left = 7;
                    match parse_long_float(p, term, next) {
                        Err(e) if e.is_trap() => {}
                        read => break read,
                    }
                };
                assert_eq!(read.ok().map(|f| f.float_value().to_bits()), expected, "{text}");
            }
            p.ctx.reds_left = 4000;
            for read in [b_binary_to_float(p, &[bytes]), b_list_to_float(p, &[list])] {
                assert_eq!(read.map(|f| f.float_value().to_bits()), expected.ok_or_else(Exc::badarg), "{text}");
            }
        }
    }

    /// [`short_float_prefix`] and [`FloatScan`] have the same grammar: the same float, and the same rest.
    #[test]
    fn a_float_prefix_is_the_same_both_ways() {
        let guard = crate::scheduler::TestProcGuard::register(990_906);
        let p = unsafe { guard.cell.proc_mut() };
        let edge = SMALL_INT_TEXT - 1;
        let mut texts: Vec<String> = ["", "1", "1.", "1,", ".5", "1e5", "1.e5", "x1.5", " 1.5", "1..5", "1x.5"].map(String::from).into();
        let mut numbers: Vec<String> =
            ["1.5", "1,5", "0.0", "00.50", "9007199254740993.0", "1.7976931348623159"].map(String::from).into();
        for len in [edge - 2, edge - 1, edge, edge + 1, edge + 2] {
            numbers.extend([format!("1.{}", "7".repeat(len - 2)), format!("{},5", "3".repeat(len - 2))]);
            texts.extend(["3".repeat(len), format!("{}.", "3".repeat(len - 1)), format!("1.5e{}", "0".repeat(len - 4))]);
        }
        let ends = [
            "", "e", "E", "e+", "e-", "e5", "E+5", "e-5", "e05", "e308", "e309", "e-400", "e99999999999999999999", "e5e5", "e5.5", "e,5",
            "e+-5", "e+x", "ex", ".5", ",5", "x", " ", "+", "-1.5",
        ];
        texts.extend(numbers.iter().flat_map(|number| ends.map(|end| format!("{number}{end}"))));
        // What a list ends with, or goes on with, that is no text.
        let after = [Eterm::NIL, Eterm::small(7), crate::atom!("ok"), heap::make_cons(p, Eterm::small(300), Eterm::NIL)];
        let after = after.into_iter().chain([heap::make_cons(p, crate::atom!("ok"), Eterm::NIL)]).collect::<Vec<_>>();
        let (mut floats, mut none, mut long, mut turns) = (0, 0, 0, 0);
        for text in texts.iter().flat_map(|text| ["", "+", "-", "+-"].map(|sign| format!("{sign}{text}"))) {
            for &end in &after {
                let list = text.bytes().rev().fold(end, |list, byte| heap::make_cons(p, Eterm::small(byte.into()), list));
                let Some(short) = short_float_prefix(list) else {
                    long += 1;
                    assert!(text.len() >= edge, "{text}");
                    continue;
                };
                let scanned = loop {
                    p.ctx.reds_left = 1;
                    match long_float_prefix(p, list) {
                        Err(e) if e.is_trap() => turns += 1,
                        scanned => break scanned.unwrap(),
                    }
                };
                let bits = |read: Option<(f64, Eterm)>| read.map(|(value, rest)| (value.to_bits(), rest));
                assert_eq!(bits(short), bits(scanned), "{text} {end:?}");
                *(if short.is_some() { &mut floats } else { &mut none }) += 1;
            }
        }
        assert!(floats > 0 && none > 0 && long > 0 && turns > 0, "{floats} {none} {long} {turns}");
    }

    #[test]
    fn whereis_and_unregister_of_a_non_atom_are_badarg() {
        let guard = crate::scheduler::TestProcGuard::register(990_903);
        let p = unsafe { guard.cell.proc_mut() };
        let name = crate::atom::atom("rc_whereis_badarg_probe");
        // A small integer whose bits read as the registered atom's index (`atom_id`).
        let alias = Eterm::small(i64::from(name.atom_id()) << (abi::IMMED2_SHIFT - abi::SMALL_SHIFT));
        assert_eq!(alias.atom_id(), name.atom_id());
        assert_eq!(b_register(p, &[name, p.pid()]), Ok(Eterm::TRUE));
        assert_eq!(b_whereis(p, &[name]), Ok(p.pid()));
        for term in [alias, Eterm::small(0), Eterm::NIL, p.pid()] {
            assert_eq!(b_whereis(p, &[term]), Err(Exc::badarg()), "{term:?}");
            // The NIF API (`enif_whereis_pid` / `enif_whereis_port`) asks the registry directly.
            assert_eq!(scheduler::whereis(term), None, "{term:?}");
            assert_eq!(b_unregister(p, &[term]), Err(Exc::badarg()), "{term:?}");
        }
        assert_eq!(b_whereis(p, &[name]), Ok(p.pid()), "a non-atom unregistered nothing");
        assert_eq!(b_unregister(p, &[name]), Ok(Eterm::TRUE));
    }

    /// Reason 81 (`mach_verify/cert.rs`, Fable P2 on #2062): the encoder emits every literal map
    /// flat, in its serialized key order, while beamrt builds a runtime map of more than
    /// `FLAT_MAX` keys as a HAMT. A literal flat map of 3 or 40 keys, in reversed key order or in
    /// the order the equal runtime map iterates in, has that runtime map's value: `=:=`, `==`,
    /// compare (also against a third map), `hash_term`, `phash2`, lookup, `maps:merge/2` on
    /// either side, put and remove agree. Iteration (`maps:to_list/1`, `keys/1`, `values/1`)
    /// follows the stored order, so it agrees only when the literal is stored in the runtime
    /// map's order (`docs/OTP29_CONFORMANCE.md`, Map iteration order); the certified build
    /// refuses literal maps of more than 32 keys (reason 81) for that reason.
    #[test]
    fn literal_flat_map_value_matches_runtime_map() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        p.ctx.reds_left = i64::MAX / 4;
        for n in [3usize, 40] {
            let pairs: Vec<(Eterm, Eterm)> = (0..n as i64)
                .map(|i| (Eterm::small(i * 7 - 100), Eterm::small(1000 + i)))
                .collect();
            let runtime = map::from_pairs(&mut p, &pairs);
            assert_eq!(map::flat_parts(runtime).is_none(), n > map::FLAT_MAX);
            let mut reversed = pairs.clone();
            reversed.reverse();
            let runtime_order: Vec<_> = map::Entries::new(runtime).collect();
            for (in_runtime_order, order) in [(false, reversed), (true, runtime_order)] {
                let label = format!("{n} keys, runtime order {in_runtime_order}");
                let lit = map::leak_literal_flat(&mut p, &order);
                assert!(map::flat_parts(lit).is_some());
                assert!(term::eq_exact(lit, runtime) && term::eq_exact(runtime, lit), "{label}: =:=");
                assert!(term::eq(lit, runtime), "{label}: ==");
                assert_eq!(term::cmp(lit, runtime), core::cmp::Ordering::Equal, "{label}: cmp");
                assert_eq!(term::hash_term(lit, 0), term::hash_term(runtime, 0), "{label}: hash");
                assert_eq!(
                    crate::otp_hash::phash2_raw(lit),
                    crate::otp_hash::phash2_raw(runtime),
                    "{label}: phash2"
                );
                for (k, v) in &pairs {
                    assert_eq!(map::get(lit, *k), Some(*v), "{label}: get");
                }
                assert_eq!(map::get(lit, Eterm::small(1)), None, "{label}: absent key");
                let mut other = pairs.clone();
                other[n / 2].1 = Eterm::small(5000);
                let other = map::from_pairs(&mut p, &other);
                assert_eq!(term::cmp(lit, other), term::cmp(runtime, other), "{label}: cmp other");
                let small = map::from_pairs(
                    &mut p,
                    &[(Eterm::small(-100), Eterm::NIL), (Eterm::small(1), Eterm::TRUE)],
                );
                for (a, b) in [(lit, runtime), (runtime, lit), (lit, small), (small, lit), (lit, lit)] {
                    let ra = if a == lit { runtime } else { a };
                    let rb = if b == lit { runtime } else { b };
                    let got = b_maps_merge(&mut p, &[a, b]).expect("merge");
                    let want = b_maps_merge(&mut p, &[ra, rb]).expect("merge");
                    assert!(term::eq_exact(got, want), "{label}: merge");
                }
                let put = map::put(&mut p, lit, Eterm::small(2), Eterm::NIL);
                let put_rt = map::put(&mut p, runtime, Eterm::small(2), Eterm::NIL);
                assert!(term::eq_exact(put, put_rt), "{label}: put");
                // (The key is there, and in a literal it may be anywhere.)
                let [had, had_rt] = [lit, runtime].map(|m| map::put(&mut p, m, Eterm::small(-100), Eterm::NIL));
                assert!(map::size(had) == n && term::eq_exact(had, had_rt), "{label}: put again");
                let rm = map::remove(&mut p, lit, Eterm::small(-100));
                let rm_rt = map::remove(&mut p, runtime, Eterm::small(-100));
                assert!(term::eq_exact(rm, rm_rt), "{label}: remove");
                if in_runtime_order {
                    let iters: [fn(&mut Process, &[Eterm]) -> BifResult; 3] =
                        [b_maps_to_list, b_maps_keys, b_maps_values];
                    for f in iters {
                        let got = f(&mut p, &[lit]).expect("list");
                        let want = f(&mut p, &[runtime]).expect("list");
                        assert!(term::eq_exact(got, want), "{label}: iteration order");
                    }
                }
            }
        }
    }

    #[test]
    fn integer_text_fast_paths_preserve_boundaries() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        for value in [0, 1, -1, 35, -1295, term::MIN_SMALL, term::MAX_SMALL] {
            let input = Eterm::small(value);
            for radix in 2..=36 {
                let args = [input, Eterm::small(radix as i64)];
                let expected = Int::from_i64(value).to_string_radix(radix);
                let bin = b_integer_to_binary(&mut p, &args).expect("valid integer");
                assert_eq!(crate::binary::as_bytes(bin), Some(expected.as_bytes()));
                assert_eq!(b_binary_to_integer(&mut p, &[bin, args[1]]), Ok(input));
                let list = b_integer_to_list(&mut p, &args).expect("valid integer");
                assert_eq!(charlist_to_string(list).as_deref(), Some(expected.as_str()));
                assert_eq!(b_list_to_integer(&mut p, &[list, args[1]]), Ok(input));
            }
        }
        for (text, expected) in [
            ("+00042", "42"),
            ("-0", "0"),
            ("576460752303423488", "576460752303423488"),
            ("-576460752303423489", "-576460752303423489"),
            ("9223372036854775808", "9223372036854775808"),
            ("000000000000000000000000042", "42"),
        ] {
            let bin = heap::make_binary(&mut p, text.as_bytes());
            let list = heap::make_charlist(&mut p, text);
            for got in [
                b_binary_to_integer(&mut p, &[bin]),
                b_list_to_integer(&mut p, &[list]),
            ] {
                assert_eq!(got.expect("valid decimal").to_string(), expected);
            }
        }
        for text in ["", "+", "-", "++1", " 42", "42 ", "4_2", "４２", "12\0"] {
            let bin = heap::make_binary(&mut p, text.as_bytes());
            let list = heap::make_charlist(&mut p, text);
            assert_eq!(b_binary_to_integer(&mut p, &[bin]), Err(Exc::badarg()));
            assert_eq!(b_list_to_integer(&mut p, &[list]), Err(Exc::badarg()));
        }
        let backing = heap::make_binary(&mut p, &[0x9a, 0x19, 0]);
        let unaligned = heap::make_sub_binary(&mut p, backing, 1, 16);
        assert_eq!(
            b_binary_to_integer(&mut p, &[unaligned]),
            Ok(Eterm::small(42))
        );
        let partial = heap::make_sub_binary(&mut p, backing, 1, 15);
        assert_eq!(b_binary_to_integer(&mut p, &[partial]), Err(Exc::badarg()));
        let improper = heap::make_cons(&mut p, Eterm::small(49), Eterm::small(50));
        assert_eq!(b_list_to_integer(&mut p, &[improper]), Err(Exc::badarg()));
    }

    /// `reverse/2` that gives up its slice again and again answers what it does in one, in the young heap and
    /// past it: a slice leaves the heap top above the cells it wrote, and a collection asked for between two
    /// slices waits, as the continuation's terms are no roots.
    #[test]
    fn reverse_answers_the_same_in_slices() {
        let n = ELEMS_PER_RED * 40;
        let elems: Vec<Eterm> = (0..n as i64).map(Eterm::small).collect();
        for collect in [false, true] {
            let stack = crate::asm_ctx::alloc_stack(64 * 1024);
            let mut p = Process::new(1, crate::process::Entry::Rust(None), 8 * n, stack);
            let list = heap::make_list(&mut p, &elems);
            let mut slices = 0;
            let reversed = loop {
                p.ctx.reds_left = 1;
                let top = p.ctx.heap_top() as usize;
                match b_reverse2(&mut p, &[list, Eterm::NIL]) {
                    Ok(reversed) => break reversed,
                    Err(exception) => assert!(exception.is_trap()),
                }
                slices += 1;
                let written = p.ctx.heap_top() as usize - top;
                assert_eq!(written, if collect && slices > 1 { 0 } else { 16 * ELEMS_PER_RED });
                if collect {
                    let collections = p.heap.gc_count;
                    assert_eq!(crate::gc::collect_at_suspend(&mut p, true), crate::gc::Collected::Later);
                    assert_eq!(p.heap.gc_count, collections);
                    assert_eq!(p.ctx.heap_limit(), p.ctx.heap_top());
                }
            };
            assert_eq!(slices, 39);
            assert!(reversed.list_iter().eq(elems.iter().rev().copied()));
            assert!(list.list_iter().eq(elems.iter().copied()));
        }
    }

    #[test]
    fn iolist_inline_spilled_and_trapped_paths_preserve_bytes() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let leading_bits = heap::make_binary(&mut p, &[0b1000_0010, 0]);
        let unaligned = heap::make_sub_binary(&mut p, leading_bits, 1, 8);
        let small = heap::make_cons(&mut p, Eterm::small(64), unaligned);
        let bin = b_iolist_to_binary(&mut p, &[small]).expect("valid iolist");
        assert_eq!(crate::binary::as_bytes(bin), Some(&b"@\x04"[..]));

        let tail = heap::make_binary(&mut p, &[9; 520]);
        let mut deep = heap::make_list(&mut p, &[Eterm::small(8)]);
        for _ in 0..(ELEMS_PER_RED * 2) {
            deep = heap::make_list(&mut p, &[deep, Eterm::small(7)]);
        }
        let data = heap::make_cons(&mut p, deep, tail);
        let mut expected = vec![8];
        expected.extend(std::iter::repeat_n(7, ELEMS_PER_RED * 2));
        expected.extend([9; 520]);
        p.ctx.reds_left = 1;
        assert_eq!(b_iolist_to_binary(&mut p, &[data]), Err(Exc::trap()));
        p.ctx.reds_left = abi::CONTEXT_REDS;
        let out = b_iolist_to_binary(&mut p, &[data]).expect("valid trapped iolist");
        assert_eq!(crate::binary::as_bytes(out), Some(expected.as_slice()));

        let iovec = b_iolist_to_iovec(&mut p, &[data]).expect("valid iovec");
        let segments: Vec<_> = iovec.list_iter().collect();
        assert_eq!(segments.len(), 2);
        assert_eq!(segments[1], tail);
        assert_eq!(
            crate::binary::as_bytes(segments[0]),
            Some(&expected[..expected.len() - 520]),
        );
        let bad = heap::make_cons(&mut p, Eterm::small(256), Eterm::NIL);
        assert_eq!(b_iolist_to_binary(&mut p, &[bad]), Err(Exc::badarg()));
    }

    #[test]
    fn iolist_binary_head_traps_before_the_leaf_at_a_reduction_boundary() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let large = heap::make_binary(&mut p, &[7; 520]);
        let mut elements = vec![Eterm::small(9); ELEMS_PER_RED - 1];
        elements.extend([large, Eterm::small(8)]);
        let data = heap::make_list(&mut p, &elements);

        // The last cons spends one reduction, with the binary still pending.
        p.ctx.reds_left = 1;
        assert_eq!(b_iolist_to_iovec(&mut p, &[data]), Err(Exc::trap()));
        assert_eq!(p.ctx.reds_left, 0);
        let mut saved = take_trap::<IoState>(&mut p, BIF_IOLIST).expect("iolist trap");
        assert_eq!(saved.out.inline_values(), &[9; ELEMS_PER_RED - 1]);
        assert!(saved.segments.is_empty());
        assert_eq!(saved.stack.pop(), Some(large));
        saved.stack.push(large);
        assert_eq!(set_trap(&mut p, BIF_IOLIST, *saved), Exc::trap());
        p.ctx.reds_left = 1;
        let segments = b_iolist_to_iovec(&mut p, &[data]).expect("resumed iovec");
        let segments: Vec<_> = segments.list_iter().collect();
        assert_eq!(segments.len(), 3);
        assert_eq!(crate::binary::as_bytes(segments[0]), Some(&[9; ELEMS_PER_RED - 1][..]));
        assert_eq!(segments[1], large);
        assert_eq!(crate::binary::as_bytes(segments[2]), Some(&[8][..]));
        assert_eq!(p.ctx.reds_left, 1);

        // A fractional binary fails during head validation, before its cons
        // can consume the last reduction and trap.
        let partial = heap::make_sub_binary(&mut p, large, 3, 7);
        elements[ELEMS_PER_RED - 1] = partial;
        let bad = heap::make_list(&mut p, &elements);
        for convert in [b_iolist_to_iovec, b_iolist_to_binary] {
            p.ctx.reds_left = 1;
            assert_eq!(convert(&mut p, &[bad]), Err(Exc::badarg()));
            assert_eq!(p.ctx.reds_left, 1);
            assert!(p.trap.is_none());
        }
    }

    /// Past the presize point, both sizings give the same binary across slices, whichever the
    /// target uses.
    #[test]
    fn iolist_to_binary_gives_the_same_bytes_with_either_sizing() {
        let mut want: Option<Vec<u8>> = None;
        for sizing in [crate::bulk::OutputSizing::MeasureFirst, crate::bulk::OutputSizing::GrowThenJoin] {
            let mut p = Process::new(
                1,
                crate::process::Entry::Rust(None),
                crate::process::MIN_HEAP_SIZE,
                crate::asm_ctx::alloc_stack(64 * 1024),
            );
            let chunk: Vec<u8> = (0..65_536u32).map(|i| (i % 253) as u8).collect();
            let bin = heap::make_binary(&mut p, &chunk);
            let mut cells = Vec::new();
            for i in 0..48 {
                cells.push(bin);
                cells.push(heap::make_list(&mut p, &[Eterm::small(i), Eterm::small(255 - i)]));
            }
            let data = heap::make_list(&mut p, &cells);
            p.ctx.reds_left = 1000;
            let mut result = continue_iolist(
                &mut p,
                IoState::new(IoBuffer::new(), IoBuffer::new(), sizing),
                data,
                0,
                false,
            );
            let mut slices = 1;
            let mut presized = false;
            while result == Err(Exc::trap()) {
                presized |= p
                    .trap
                    .as_ref()
                    .and_then(|trap| trap.saved::<IoState>())
                    .is_some_and(|st| !matches!(st.presize, Presize::Pending));
                p.ctx.reds_left = 1000;
                result = b_iolist_to_binary(&mut p, &[data]);
                slices += 1;
            }
            assert!(slices > 1, "{sizing:?} took one slice");
            // Measuring first measured the rest once the output passed `PRESIZE_BYTES`;
            // growing never does.
            assert_eq!(presized, sizing == crate::bulk::OutputSizing::MeasureFirst, "{sizing:?}");
            let bytes = crate::binary::as_bytes(result.expect("iodata")).unwrap().to_vec();
            assert_eq!(bytes.len(), 48 * (65_536 + 2));
            match &want {
                None => want = Some(bytes),
                Some(w) => assert_eq!(&bytes, w, "{sizing:?}"),
            }
        }
    }

    #[test]
    fn iolist_short_handoff_preserves_output_and_reductions() {
        fn run(p: &mut Process, data: Eterm, short: bool) -> (Result<Vec<u8>, Exc>, Vec<i64>) {
            p.ctx.reds_left = 4;
            let mut result = if short {
                b_iolist_to_binary(p, &[data])
            } else {
                continue_iolist(
                    p,
                    IoState::new(IoBuffer::new(), IoBuffer::new(), crate::bulk::OUTPUT_SIZING),
                    data,
                    0,
                    false,
                )
            };
            let mut remaining = vec![p.ctx.reds_left];
            while result == Err(Exc::trap()) {
                p.ctx.reds_left = 1;
                result = b_iolist_to_binary(p, &[data]);
                remaining.push(p.ctx.reds_left);
            }
            (
                result.map(|bin| crate::binary::as_bytes(bin).unwrap().to_vec()),
                remaining,
            )
        }
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let backing = heap::make_binary(&mut p, &[0xff; 520]);
        let unaligned = heap::make_sub_binary(&mut p, backing, 3, 519 * 8);
        let bad_tail = heap::make_sub_binary(&mut p, backing, 3, 519 * 8 - 1);
        let mut bytes = vec![Eterm::small(0); INLINE_IOLIST_STEPS - 3];
        bytes.extend([backing, Eterm::small(255), unaligned, backing]);
        bytes.extend(std::iter::repeat_n(Eterm::small(9), 100));
        let data = heap::make_list(&mut p, &bytes);
        let mut deep = data;
        for _ in 0..17 {
            deep = heap::make_list(&mut p, &[deep, Eterm::small(7)]);
        }
        let mut improper = bad_tail;
        for &byte in bytes.iter().rev() {
            improper = heap::make_cons(&mut p, byte, improper);
        }
        let invalid_byte = heap::make_list(&mut p, &[data, Eterm::small(256)]);
        let terminal_binary = heap::make_cons(&mut p, data, unaligned);
        for data in [data, deep, improper, invalid_byte, terminal_binary] {
            assert_eq!(run(&mut p, data, true), run(&mut p, data, false));
            assert!(p.trap.is_none());
        }
        assert_eq!(run(&mut p, improper, true).0, Err(Exc::badarg()));
        assert_eq!(run(&mut p, invalid_byte, true).0, Err(Exc::badarg()));
    }

    #[test]
    fn short_iolist_builds_heap_and_refc_results() {
        let mut p = Process::new(
            2,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        for len in [
            3,
            80,
            INLINE_IOLIST_BYTES - 2,
            INLINE_IOLIST_BYTES - 1,
            INLINE_IOLIST_BYTES,
            2048,
        ] {
            let bytes = vec![10; len];
            let tail = heap::make_binary(&mut p, &bytes);
            let nested = heap::make_list(&mut p, &[Eterm::NIL, Eterm::small(11)]);
            let data = heap::make_list(&mut p, &[nested, tail, Eterm::small(12)]);
            let result = short_iolist_to_binary(&mut p, data).expect("bounded aligned iodata");
            let expected = [&[11][..], &bytes, &[12]].concat();
            assert_eq!(crate::binary::as_bytes(result), Some(expected.as_slice()));
        }
    }

    #[test]
    fn short_iolist_nursery_direct_boundaries_and_spills() {
        let mut p = Process::new(
            2,
            crate::process::Entry::Rust(None),
            4096,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );

        // 1. Empty, single-byte, and every copy_small_bytes size class (0..=20, 63, 64, 65).
        let empty = b_iolist_to_binary(&mut p, &[Eterm::NIL]).expect("empty iolist");
        assert_eq!(crate::binary::as_bytes(empty), Some(&[][..]));
        assert_eq!(empty.subtag(), abi::HDR_HEAP_BIN);

        for chunk_len in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 12, 16, 17, 20, 63, 64, 65] {
            let payload: Vec<u8> = (0..chunk_len).map(|i| (i as u8).wrapping_add(1)).collect();
            let bin = heap::make_binary(&mut p, &payload);
            let iolist = heap::make_list(&mut p, &[bin]);
            // Poison uncommitted nursery scratch right before the direct-to-nursery call so
            // trailing-padding zeroing and exact heap_top advancement are verified.
            let top_before = p.ctx.heap_top();
            let limit = p.ctx.heap_limit();
            assert!(
                top_before < limit && (limit as usize - top_before as usize) >= SMALL_IOLIST_WORDS * 8,
                "nursery must have room for direct-to-nursery test"
            );
            unsafe {
                core::ptr::write_bytes(top_before as *mut u8, 0xAA, SMALL_IOLIST_WORDS * 8);
            }
            let out = b_iolist_to_binary(&mut p, &[iolist]).expect("chunk iolist");
            assert_eq!(crate::binary::as_bytes(out), Some(payload.as_slice()));
            if chunk_len <= crate::term::HEAP_BIN_LIMIT {
                assert_eq!(out.subtag(), abi::HDR_HEAP_BIN);
                let words = chunk_len.div_ceil(8);
                assert_eq!(
                    p.ctx.heap_top(),
                    unsafe { top_before.add(2 + words) },
                    "direct-to-nursery fast path must advance heap_top by exactly 2 + ceil(len/8) words"
                );
                if words > 0 && chunk_len & 7 != 0 {
                    let last_word = unsafe { *out.boxed_ptr().add(1 + words) };
                    let tail_bytes = last_word.to_le_bytes();
                    for &b in &tail_bytes[chunk_len & 7..] {
                        assert_eq!(b, 0, "trailing padding byte must be zeroed");
                    }
                }
            } else {
                assert_eq!(out.subtag(), abi::HDR_REFC_BIN);
            }
        }

        // 2. Improper iolists (valid binary tail + invalid integer tail).
        let a = heap::make_binary(&mut p, b"ab");
        let b = heap::make_binary(&mut p, b"cd");
        let improper_ok = heap::make_cons(&mut p, a, b);
        let out = b_iolist_to_binary(&mut p, &[improper_ok]).expect("improper binary tail");
        assert_eq!(crate::binary::as_bytes(out), Some(&b"abcd"[..]));

        let inner_improper = heap::make_cons(&mut p, Eterm::small(b'y' as i64), b);
        let nested_improper =
            heap::make_list(&mut p, &[Eterm::small(b'x' as i64), inner_improper]);
        let out = b_iolist_to_binary(&mut p, &[nested_improper]).expect("nested improper");
        assert_eq!(crate::binary::as_bytes(out), Some(&b"xycd"[..]));

        let improper_bad = heap::make_cons(&mut p, a, Eterm::small(42));
        assert_eq!(b_iolist_to_binary(&mut p, &[improper_bad]), Err(Exc::badarg()));

        // 3. Unaligned bitstrings: byte-length unaligned succeeds, non-byte-multiple fails.
        let backing = heap::make_binary(
            &mut p,
            &[0xE0 | (b'K' >> 3), (b'K' << 5) | (b'i' >> 3), b'i' << 5],
        );
        let unaligned_ok = heap::make_sub_binary(&mut p, backing, 3, 16);
        let list_unaligned = heap::make_list(&mut p, &[a, unaligned_ok]);
        let out = b_iolist_to_binary(&mut p, &[list_unaligned]).expect("unaligned byte-length");
        assert_eq!(crate::binary::as_bytes(out), Some(&b"abKi"[..]));

        let non_byte_bits = heap::make_sub_binary(&mut p, backing, 0, 3);
        let list_non_byte = heap::make_list(&mut p, &[a, non_byte_bits]);
        assert_eq!(b_iolist_to_binary(&mut p, &[list_non_byte]), Err(Exc::badarg()));

        // 4. Deep nesting: > SMALL_IOLIST_TAILS (16), > INLINE_IOLIST_TAILS (64), and 1000-deep.
        for depth in [20usize, 80, 1000] {
            let mut cur = Eterm::small(b'z' as i64);
            for _ in 0..depth {
                cur = heap::make_list(&mut p, &[cur, Eterm::small(b'!' as i64)]);
            }
            p.ctx.reds_left = 10_000;
            let mut res = b_iolist_to_binary(&mut p, &[cur]);
            while res == Err(Exc::trap()) {
                p.ctx.reds_left = 10_000;
                res = b_iolist_to_binary(&mut p, &[cur]);
            }
            let out = res.expect("deeply nested iolist");
            let bytes = crate::binary::as_bytes(out).expect("aligned result");
            assert_eq!(bytes.len(), 1 + depth);
            assert_eq!(bytes[0], b'z');
            assert!(bytes[1..].iter().all(|&c| c == b'!'));
        }

        // 5. Mid-walk badarg must not advance heap_top.
        let bad_mid = heap::make_list(&mut p, &[a, Eterm::small(256)]);
        let top_before = p.ctx.heap_top();
        assert_eq!(b_iolist_to_binary(&mut p, &[bad_mid]), Err(Exc::badarg()));
        assert_eq!(p.ctx.heap_top(), top_before);

        // 6. Nursery nearly full (< SMALL_IOLIST_WORDS) falls back cleanly.
        let mut p2 = Process::new(
            3,
            crate::process::Entry::Rust(None),
            256,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let a2 = heap::make_binary(&mut p2, b"ab");
        let b2 = heap::make_binary(&mut p2, b"cd");
        let small_io = heap::make_list(&mut p2, &[a2, b2]);
        let saved_limit = p2.ctx.heap_limit();
        assert!((saved_limit as usize - p2.ctx.heap_top() as usize) >= 4 * 8);
        p2.ctx.set_heap_limit(unsafe { p2.ctx.heap_top().add(4) });
        let out = b_iolist_to_binary(&mut p2, &[small_io]).expect("low-nursery fallback");
        assert_eq!(crate::binary::as_bytes(out), Some(&b"abcd"[..]));
        p2.ctx.set_heap_limit(saved_limit);
    }

    #[test]
    fn display_string_handles_deep_nesting_without_stack_overflow() {
        let mut f = heap::HeapFrag::new();
        let mut t = Eterm::small(1);
        for _ in 0..10_000 {
            t = heap::make_tuple(&mut f, &[t]);
        }
        let s = display_bytes(t);
        assert_eq!(s.len(), 20_001);
        assert!(s.starts_with(b"{{{"));
        assert!(s.ends_with(b"}}}"));

        // Deeply nested left-recursive list [[[[1]]]].
        let mut l = Eterm::small(1);
        for _ in 0..10_000 {
            l = heap::make_cons(&mut f, l, Eterm::NIL);
        }
        let sl = display_bytes(l);
        assert_eq!(sl.len(), 20_001);
        assert!(sl.starts_with(b"[[["));
        assert!(sl.ends_with(b"]]]"));
    }

    /// As OTP 29.1.2 writes them, byte for byte.
    #[test]
    fn display_writes_strings_as_latin1_and_atoms_as_utf8() {
        let mut f = heap::HeapFrag::new();
        for (text, shown) in [
            ("a\t\r\n\"\\", &b"\"a\t\r\\n\\\"\\\""[..]),
            ("\u{a0}\u{ff}", b"\"\xa0\xff\""),
            ("a\u{100}", b"[97,256]"),
            ("a\u{b}", b"[97,11]"),
            ("a\u{7f}", b"[97,127]"),
        ] {
            assert_eq!(display_bytes(heap::make_charlist(&mut f, text)), shown, "{text:?}");
        }
        for (name, shown) in [
            ("end", "end"),
            ("a_1Z", "a_1Z"),
            ("\u{df}\u{ff}\u{c0}", "\u{df}\u{ff}\u{c0}"),
            ("a@b", "'a@b'"),
            ("\u{c0}", "'\u{c0}'"),
            ("a\u{b5}", "'a\u{b5}'"),
            ("a\u{f7}", "'a\u{f7}'"),
            ("a\u{100}", "'a\u{100}'"),
            ("", "''"),
            ("'\\\"", "'\\'\\\\\"'"),
            ("\0\u{8}\t\n\u{b}\u{c}\r\u{1b}\u{7f}\u{9f}", "'\\000\\b\\t\\n\\v\\f\\r\\033\u{7f}\\237'"),
        ] {
            assert_eq!(display_bytes(atom::atom(name)), shown.as_bytes(), "{name:?}");
        }
    }

    #[test]
    fn parse_halt_args_validates_status_and_options() {
        let mut f = heap::HeapFrag::new();
        assert_eq!(parse_halt_args(&[]).unwrap(), (HaltStatus::Code(0), true));
        assert_eq!(
            parse_halt_args(&[Eterm::small(0)]).unwrap(),
            (HaltStatus::Code(0), true)
        );
        assert_eq!(
            parse_halt_args(&[Eterm::small(42)]).unwrap(),
            (HaltStatus::Code(42), true)
        );
        assert_eq!(
            parse_halt_args(&[crate::atom!("abort")]).unwrap(),
            (HaltStatus::Abort, true)
        );
        let slogan = heap::make_charlist(&mut f, "bye");
        assert_eq!(
            parse_halt_args(&[slogan]).unwrap(),
            (HaltStatus::Slogan("bye".into()), true)
        );
        let opt_flush_false = heap::make_tuple(&mut f, &[crate::atom!("flush"), Eterm::FALSE]);
        let opt_no_flush = heap::make_list(&mut f, &[opt_flush_false]);
        assert_eq!(
            parse_halt_args(&[Eterm::small(0), opt_no_flush]).unwrap(),
            (HaltStatus::Code(0), false)
        );

        // Invalid statuses must raise badarg, never exit(0).
        for bad in [
            Eterm::UNDEFINED,
            Eterm::small(-1),
            crate::atom!("bogus"),
            heap::make_float(&mut f, 1.0),
            heap::make_tuple(&mut f, &[Eterm::small(1)]),
            heap::make_cons(&mut f, Eterm::small(97), crate::atom!("b")),
            heap::make_list(&mut f, &[Eterm::small(-1)]),
            heap::make_list(&mut f, &[Eterm::small(0x110000)]),
        ] {
            assert_eq!(parse_halt_args(&[bad]), Err(Exc::badarg()));
        }

        // Invalid options must raise badarg.
        let bad_opt1 = heap::make_list(&mut f, &[crate::atom!("bogus")]);
        let bad_flush_tup =
            heap::make_tuple(&mut f, &[crate::atom!("flush"), crate::atom!("nope")]);
        let bad_opt2 = heap::make_list(&mut f, &[bad_flush_tup]);
        for bad_opts in [bad_opt1, bad_opt2, crate::atom!("not_a_list")] {
            assert_eq!(
                parse_halt_args(&[Eterm::small(0), bad_opts]),
                Err(Exc::badarg())
            );
        }
    }

    #[test]
    fn tuple_bifs_reject_arity_above_otp_max_arityval() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let over = Eterm::small((MAX_TUPLE_ARITY + 1) as i64);
        assert_eq!(b_make_tuple(&mut p, &[over, Eterm::NIL]), Err(Exc::badarg()));
        assert_eq!(
            b_make_tuple(&mut p, &[over, Eterm::NIL, Eterm::NIL]),
            Err(Exc::badarg())
        );
        assert_eq!(MAX_TUPLE_ARITY, 16_777_215);
    }

    /// `erlang:system_info(process_limit)` is the number of process stacks the address space
    /// holds (`exports::process_limit`), not OTP's largest `+P`. OTP 29.1.2 reports its `+P`
    /// (1048576 by default) and raises `system_limit` at a spawn beyond it.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn process_limit_is_the_stacks_the_address_space_holds() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let limit = crate::exports::process_limit();
        let reported =
            b_system_info(&mut p, &[crate::atom!("process_limit")]).expect("process_limit");
        assert_eq!(reported, Eterm::small(limit as i64));
        let space = crate::sys::memory::stack_address_space();
        assert_eq!(limit, (space / crate::exports::COMPILED_STACK_RESERVE).min(1 << 27));
        // x86-64 Linux with no address-space limit: 128 TiB of 64 MiB stacks.
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) && space == 1 << 47 {
            assert_eq!(limit, 1 << 21);
        }
    }

    #[test]
    fn erlang_memory_invariants_and_validation() {
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let all = b_memory0(&mut p, &[]).expect("memory/0");
        assert_eq!(all.proper_list_len(), Some(9));
        let mut map = std::collections::HashMap::new();
        for pair in all.list_iter() {
            let &[k, v] = pair.tuple_elems() else {
                panic!("expected 2-tuple");
            };
            map.insert(atom::name(k.atom_id()).unwrap(), v.small_value() as u64);
        }
        assert_eq!(map["total"], map["processes"] + map["system"]);
        assert!(map["processes"] >= map["processes_used"]);
        assert!(map["atom"] >= map["atom_used"]);
        assert!(map["system"] >= map["atom"] + map["binary"] + map["code"] + map["ets"]);

        // Concurrent ETS unit tests may allocate/delete tables between memory/0 and memory(ets),
        // so assert a valid non-negative byte count rather than snapshot equality.
        let ets_single = b_memory1(&mut p, &[crate::atom!("ets")]).expect("memory(ets)");
        assert!(ets_single.as_small().is_some_and(|v| v >= 0));

        let empty_list = b_memory1(&mut p, &[Eterm::NIL]).expect("memory([])");
        assert_eq!(empty_list, Eterm::NIL);

        let subset = heap::make_list(&mut p, &[crate::atom!("ets"), crate::atom!("total")]);
        let res = b_memory1(&mut p, &[subset]).expect("memory([ets, total])");
        assert_eq!(res.proper_list_len(), Some(2));

        assert_eq!(b_memory1(&mut p, &[crate::atom!("bogus")]), Err(Exc::badarg()));
        let improper = heap::make_cons(&mut p, crate::atom!("ets"), crate::atom!("total"));
        assert_eq!(b_memory1(&mut p, &[improper]), Err(Exc::badarg()));

        // `{memory_internal, Ref, Opts}` rejects unknown allocator atoms.
        let r = heap::make_ref(&mut p, 1, 0);
        let bad_allocs = heap::make_list(&mut p, &[crate::atom!("bogus_alloc")]);
        let bad_req = heap::make_tuple(&mut p, &[crate::atom!("memory_internal"), r, bad_allocs]);
        assert_eq!(b_system_info(&mut p, &[bad_req]), Err(Exc::badarg()));

        // What stock erlang:memory/0 asks for besides `{memory_internal, ...}`.
        let allocs =
            b_system_info(&mut p, &[crate::atom!("alloc_util_allocators")]).expect("allocs");
        assert!(allocs.list_iter().any(|a| a == crate::atom!("eheap_alloc")));
        assert!(!allocs.list_iter().any(|a| a == crate::atom!("mseg_alloc")));
        let areas = b_system_info(&mut p, &[crate::atom!("allocated_areas")]).expect("areas");
        let keys: Vec<Eterm> = areas.list_iter().map(|t| t.tuple_elems()[0]).collect();
        assert_eq!(keys, [crate::atom!("atom_space"), crate::atom!("loaded_code")]);
        let snap = MemorySnapshot::collect(&p);
        assert_eq!(snap.alloc_bytes("eheap_alloc"), snap.processes);
        assert_eq!(
            snap.alloc_bytes("eheap_alloc")
                + snap.alloc_bytes("binary_alloc")
                + snap.alloc_bytes("ets_alloc")
                + snap.alloc_bytes("literal_alloc")
                + snap.alloc_bytes("sl_alloc"),
            snap.total
        );

        // `os_version` parses standard Unix uname release strings.
        assert_eq!(parse_os_version("6.12.118+deb13-amd64"), (6, 12, 118));
        assert_eq!(parse_os_version("24.3.0"), (24, 3, 0));
        assert_eq!(parse_os_version("7.6"), (7, 6, 0));
        assert_eq!(parse_os_version("unknown"), (0, 0, 0));

        // `port_info/1` returns `undefined` for unregistered atoms and `badarg` for non-ports.
        assert_eq!(
            b_port_info(&mut p, &[crate::atom!("no_such_port_test")]),
            Ok(Eterm::UNDEFINED)
        );
        assert_eq!(b_port_info(&mut p, &[Eterm::small(123)]), Err(Exc::badarg()));
    }
}
