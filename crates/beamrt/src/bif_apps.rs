//! Track 11A: the BIFs popular Erlang/Elixir apps reach at run time that beamrt lacked
//! (`docs/POPULAR_APPS_AUDIT.md` §4 P1-1/P1-2; reproducer `gaps/pa_gap_bifs.erl`).
//!
//! Every BIF follows the OTP 29.1 ERTS implementation (`bif.c`, `erl_bif_info.c`,
//! `dist.c`, `erlang.erl`, `erts_internal.erl`) including its `badarg` cases.

use crate::atom;
use crate::bif::{fold_options, option_flags, option_switches, BifResult, Exc, Fold, BIF_IS_7BIT, BIF_MAP_LINKS};
use crate::bignum::{Conversion, Int};
use crate::float_fmt::{self, FloatFormat};
use crate::heap;
use crate::map;
use crate::process::{AliasMode, Process};
use crate::scheduler;
use crate::term::{self, Eterm, Glance, Printer, Style};
use beamc_core::abi;
use std::sync::OnceLock;

fn a(s: &str) -> Eterm {
    atom::atom(s)
}

fn bool_arg(t: Eterm) -> Result<bool, Exc> {
    match t {
        Eterm::TRUE => Ok(true),
        Eterm::FALSE => Ok(false),
        _ => Err(Exc::badarg()),
    }
}

/// Elements of a proper list, else `badarg`.
fn list(t: Eterm) -> Result<Vec<Eterm>, Exc> {
    t.proper_list_len().ok_or_else(Exc::badarg)?;
    Ok(t.list_iter().collect())
}

/// `{Key, Value}` of a 2-tuple.
fn pair(t: Eterm) -> Option<(Eterm, Eterm)> {
    (t.is_tuple() && t.tuple_elems().len() == 2).then(|| (t.tuple_elems()[0], t.tuple_elems()[1]))
}

// ------------------------------------------------------------------------------------------
// Floats
// ------------------------------------------------------------------------------------------

struct FloatOptions {
    fmt: u8,
    compact: bool,
    decimals: i32,
}

impl Fold for FloatOptions {
    const ID: usize = crate::bif::BIF_FLOAT_OPTIONS;
}

/// Parses a `float_to_list/2` option list (`do_float_to_charbuf`: later options win).
fn float_format(p: &mut Process, opts: Eterm) -> Result<FloatFormat, Exc> {
    let first = FloatOptions { fmt: 0, compact: false, decimals: 0 };
    let FloatOptions { fmt, compact, decimals } = fold_options(p, opts, first, |format, o, _| {
        if o == crate::atom!("compact") {
            format.compact = true;
        } else if o == crate::atom!("short") {
            format.fmt = 1;
        } else {
            match pair(o) {
                Some((k, v)) if v.is_small() && (k == crate::atom!("decimals") || k == crate::atom!("scientific")) => {
                    // ERTS keeps the option in a C `int`.
                    format.decimals = v.small_value() as i32;
                    format.fmt = if k == crate::atom!("decimals") { 2 } else { 3 };
                }
                _ => return Err(Exc::badarg()),
            }
        }
        Ok(())
    })?;
    Ok(match fmt {
        0 => FloatFormat::Legacy,
        1 => FloatFormat::Short,
        2 => FloatFormat::Fixed { decimals, compact },
        _ => FloatFormat::Scientific(decimals),
    })
}

fn float_text<'a>(p: &mut Process, x: &[Eterm], buffer: &'a mut [u8; float_fmt::FBUF]) -> Result<&'a [u8], Exc> {
    if !x[0].is_float() {
        return Err(Exc::badarg());
    }
    let fmt = match x.get(1) {
        Some(&o) => float_format(p, o)?,
        None => FloatFormat::Legacy,
    };
    float_fmt::format(x[0].float_value(), fmt, buffer).ok_or_else(Exc::badarg)
}

/// `erlang:float_to_list/1,2`.
pub fn float_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut buffer = [0; float_fmt::FBUF];
    let bytes = float_text(p, x, &mut buffer)?;
    Ok(heap::make_bytelist(p, bytes))
}

/// `erlang:float_to_binary/1,2`.
pub fn float_to_binary(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut buffer = [0; float_fmt::FBUF];
    let bytes = float_text(p, x, &mut buffer)?;
    Ok(heap::make_binary(p, bytes))
}

// ------------------------------------------------------------------------------------------
// Time
// ------------------------------------------------------------------------------------------

const NATIVE_TIME_TICKS: i64 = 1_000_000_000;

pub fn native_time_unit(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::small(NATIVE_TIME_TICKS))
}

/// Ticks per second of a symbolic time unit: the units and their deprecated plural forms.
/// `native` and `perf_counter` are nanoseconds in beamrt.
fn atom_unit_ticks(u: Eterm) -> Option<i64> {
    static UNITS: OnceLock<[(Eterm, i64); 10]> = OnceLock::new();
    let units = UNITS.get_or_init(|| {
        [
            ("native", NATIVE_TIME_TICKS),
            ("nanosecond", NATIVE_TIME_TICKS),
            ("microsecond", 1_000_000),
            ("millisecond", 1_000),
            ("second", 1),
            ("perf_counter", NATIVE_TIME_TICKS),
            ("nano_seconds", NATIVE_TIME_TICKS),
            ("micro_seconds", 1_000_000),
            ("milli_seconds", 1_000),
            ("seconds", 1),
        ]
        .map(|(name, ticks)| (atom::atom(name), ticks))
    });
    units
        .iter()
        .find(|(name, _)| *name == u)
        .map(|(_, ticks)| *ticks)
}

/// Ticks per second of a unit that fits a machine word: every symbolic unit and the
/// positive small integers.
fn unit_ticks_small(u: Eterm) -> Option<i64> {
    if u.is_atom() {
        return atom_unit_ticks(u);
    }
    u.as_small().filter(|&n| n > 0)
}

/// Ticks per second of a time unit (`erlang:convert_time_unit/3`): the symbolic units and
/// positive integers of any size.
fn unit_ticks(u: Eterm) -> Option<Int> {
    if let Some(ticks) = unit_ticks_small(u) {
        return Some(Int::from_i64(ticks));
    }
    if u.is_atom() {
        return None;
    }
    let n = Int::from_term(u)?;
    (n.cmp_int(&Int::zero()) == core::cmp::Ordering::Greater).then_some(n)
}

/// [`convert`] on machine integers.
fn convert_small(t: i64, from: i64, to: i64) -> i128 {
    if from == to {
        return i128::from(t);
    }
    // `from` is positive, so Euclidean division is the floor.
    (i128::from(t) * i128::from(to)).div_euclid(i128::from(from))
}

/// A native time (`erlang:monotonic_time/0,1`, `system_time/0,1`) in `unit`, or in native units when absent.
/// The clock is read once, by the turn that begins: in a unit so wide that the conversion takes more, they go
/// on with what that has read. What it says may be of any size: a Wasm host gives its time in milliseconds.
pub(crate) fn native_time_in(p: &mut Process, read: impl FnOnce() -> i128, unit: Option<Eterm>) -> BifResult {
    let wide = |ns: i128| Int::from_u128(ns.unsigned_abs(), ns < 0);
    let ticks = || Int::from_i64(NATIVE_TIME_TICKS);
    let Some(unit) = unit else {
        return Ok(heap::make_int_i128(p, read()));
    };
    if let Some(to) = unit_ticks_small(unit) {
        let ns = read();
        if to == NATIVE_TIME_TICKS {
            return Ok(heap::make_int_i128(p, ns));
        }
        // (The ticks are positive, so Euclidean division is the floor.)
        return match ns.checked_mul(i128::from(to)) {
            Some(product) => Ok(heap::make_int_i128(p, product.div_euclid(i128::from(NATIVE_TIME_TICKS)))),
            None => convert(&wide(ns), &ticks(), &Int::from_i64(to))?.to_term_checked(p).map_err(|_| Exc::badarg()),
        };
    }
    converted(p, || {
        let to = unit_ticks(unit)?;
        Some((wide(read()), ticks(), to))
    })
}

/// `floor(t * to / from)` as OTP 29 computes it (`erlang:convert_time_unit/3`,
/// `erlang.erl`): `(To * T - (From - 1)) div From` for a negative `T`, `To * T div From`
/// otherwise, `badarg` when `To * T` or that difference has more than `BIG_ARITY_MAX` limbs
/// (OTP's `system_limit` there becomes `badarg`), even if the quotient would fit. A product
/// that has more limbs whatever its value is refused before multiplying.
fn convert(t: &Int, from: &Int, to: &Int) -> Result<Int, Exc> {
    if !t.is_zero()
        && !to.is_zero()
        && crate::bignum::product_exceeds_limit(t.mag.len(), to.mag.len())
    {
        return Err(Exc::badarg());
    }
    let prod = to.mul(t);
    let num = if t.cmp_int(&Int::zero()) == core::cmp::Ordering::Less {
        prod.sub(&from.sub(&Int::from_i64(1)))
    } else {
        prod
    };
    if !crate::bignum::fits(&num.mag) {
        return Err(Exc::badarg());
    }
    Ok(num.divrem(from).map(|(q, _)| q).unwrap_or_else(Int::zero))
}

/// `erlang:convert_time_unit(Time, FromUnit, ToUnit)`.
pub fn convert_time_unit(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let (Some(t), Some(from), Some(to)) = (
        x[0].as_small(),
        unit_ticks_small(x[1]),
        unit_ticks_small(x[2]),
    ) {
        if from == to {
            return Ok(x[0]);
        }
        return Ok(heap::make_int_i128(p, convert_small(t, from, to)));
    }
    // No shortcut for equal units: OTP multiplies first, so `To * Time` past the limit is
    // `badarg` even then.
    converted(p, || Some((Int::from_term(x[0])?, unit_ticks(x[1])?, unit_ticks(x[2])?)))
}

/// [`convert`] of what `operands` answers, in slices if it is long; `badarg` without a result.
fn converted(p: &mut Process, operands: impl FnOnce() -> Option<(Int, Int, Int)>) -> BifResult {
    let job = match crate::bif::take_trap::<Conversion>(p, crate::bif::BIF_CONVERT_TIME_UNIT) {
        Some(job) => *job,
        None => {
            let (t, from, to) = operands().ok_or_else(Exc::badarg)?;
            if !Conversion::long(&t, &from, &to) || crate::bignum::product_exceeds_limit(t.mag.len(), to.mag.len()) {
                return convert(&t, &from, &to)?.to_term_checked(p).map_err(|_| Exc::badarg());
            }
            Conversion::new(t, from, to)
        }
    };
    job.resume(p)?.ok_or_else(Exc::badarg)
}

fn now_ns() -> i128 {
    crate::sys::clock::system_time_ns()
}

/// `erlang:time_offset/0,1`: Erlang system time minus Erlang monotonic time.
pub fn time_offset(p: &mut Process, x: &[Eterm]) -> BifResult {
    let offset = || now_ns() - scheduler::runtime().start.elapsed().as_nanos() as i128;
    // As OTP, a unit so large that the result is past `BIG_ARITY_MAX` limbs is `badarg`.
    native_time_in(p, offset, x.first().copied())
}

/// Proleptic Gregorian civil date of a day count since 1970-01-01.
fn civil_from_days(z: i64) -> (i64, i64, i64) {
    let z = z + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (yoe + era * 400 + i64::from(m <= 2), m, d)
}

/// Day count since 1970-01-01 of a proleptic Gregorian date.
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let mp = (m + 9) % 12;
    let doy = (153 * mp + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

type DateTime = [i64; 6];

fn datetime_term(p: &mut Process, dt: DateTime) -> Eterm {
    let d = heap::make_tuple(
        p,
        &[
            Eterm::small(dt[0]),
            Eterm::small(dt[1]),
            Eterm::small(dt[2]),
        ],
    );
    let t = heap::make_tuple(
        p,
        &[
            Eterm::small(dt[3]),
            Eterm::small(dt[4]),
            Eterm::small(dt[5]),
        ],
    );
    heap::make_tuple(p, &[d, t])
}

fn utc_datetime(secs: i64) -> DateTime {
    let (y, m, d) = civil_from_days(secs.div_euclid(86_400));
    let s = secs.rem_euclid(86_400);
    [y, m, d, s / 3600, s / 60 % 60, s % 60]
}

/// `{{Y, M, D}, {H, Mi, S}}` of a valid date-time term, else `None`.
fn parse_datetime(t: Eterm) -> Option<DateTime> {
    let (d, tm) = pair(t)?;
    let three = |x: Eterm| -> Option<[i64; 3]> {
        let e = (x.is_tuple() && x.tuple_elems().len() == 3).then(|| x.tuple_elems())?;
        Some([e[0].as_small()?, e[1].as_small()?, e[2].as_small()?])
    };
    let [y, mo, da] = three(d)?;
    let [h, mi, s] = three(tm)?;
    let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let mdays = [
        31,
        if leap { 29 } else { 28 },
        31,
        30,
        31,
        30,
        31,
        31,
        30,
        31,
        30,
        31,
    ];
    let ok = y >= 0
        && (1..=12).contains(&mo)
        && da >= 1
        && da <= mdays[(mo - 1) as usize]
        && (0..24).contains(&h)
        && (0..60).contains(&mi)
        && (0..60).contains(&s);
    ok.then_some([y, mo, da, h, mi, s])
}

fn unix_secs() -> i64 {
    (now_ns() / 1_000_000_000) as i64
}

/// C `struct tm` (glibc and Darwin share the leading fields; trailing room for
/// `tm_gmtoff` / `tm_zone`).
#[cfg(not(target_arch = "wasm32"))]
#[repr(C)]
#[derive(Default)]
struct Tm {
    sec: i32,
    min: i32,
    hour: i32,
    mday: i32,
    mon: i32,
    year: i32,
    wday: i32,
    yday: i32,
    isdst: i32,
    _rest: [u64; 4],
}

#[cfg(not(target_arch = "wasm32"))]
extern "C" {
    fn localtime_r(t: *const i64, tm: *mut Tm) -> *mut Tm;
    fn mktime(tm: *mut Tm) -> i64;
}

#[cfg(not(target_arch = "wasm32"))]
fn local_datetime(secs: i64) -> DateTime {
    let mut tm = Tm::default();
    // SAFETY: `localtime_r` writes the `struct tm` (fits in `Tm`).
    if unsafe { localtime_r(&secs, &mut tm) }.is_null() {
        return utc_datetime(secs);
    }
    [
        tm.year as i64 + 1900,
        tm.mon as i64 + 1,
        tm.mday as i64,
        tm.hour as i64,
        tm.min as i64,
        tm.sec as i64,
    ]
}

#[cfg(target_arch = "wasm32")]
fn local_datetime(secs: i64) -> DateTime {
    utc_datetime(secs)
}

/// `erlang:universaltime/0`.
pub fn universaltime(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(datetime_term(p, utc_datetime(unix_secs())))
}

/// `erlang:localtime/0`.
pub fn localtime(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(datetime_term(p, local_datetime(unix_secs())))
}

pub fn date(p: &mut Process, _: &[Eterm]) -> BifResult {
    let [year, month, day, ..] = local_datetime(unix_secs()).map(Eterm::small);
    Ok(heap::make_tuple(p, &[year, month, day]))
}

pub fn time(p: &mut Process, _: &[Eterm]) -> BifResult {
    let [.., hour, minute, second] = local_datetime(unix_secs()).map(Eterm::small);
    Ok(heap::make_tuple(p, &[hour, minute, second]))
}

fn datetime_seconds([year, month, day, hour, minute, second]: DateTime) -> i64 {
    days_from_civil(year, month, day) * 86_400 + hour * 3600 + minute * 60 + second
}

pub fn posixtime_to_universaltime(p: &mut Process, x: &[Eterm]) -> BifResult {
    let seconds = Int::from_term(x[0])
        .and_then(|n| n.to_i64())
        .ok_or_else(Exc::badarg)?;
    Ok(datetime_term(p, utc_datetime(seconds)))
}

pub fn universaltime_to_posixtime(p: &mut Process, x: &[Eterm]) -> BifResult {
    let dt = parse_datetime(x[0])
        .filter(|d| (1600..i64::from(i32::MAX)).contains(&d[0]))
        .ok_or_else(Exc::badarg)?;
    Ok(heap::make_int(p, datetime_seconds(dt)))
}

/// `erlang:universaltime_to_localtime/1`.
pub fn universaltime_to_localtime(p: &mut Process, x: &[Eterm]) -> BifResult {
    let dt = parse_datetime(x[0]).ok_or_else(Exc::badarg)?;
    let _ = i32::try_from(dt[0].checked_sub(1900).ok_or_else(Exc::badarg)?)
        .map_err(|_| Exc::badarg())?;
    let secs = datetime_seconds(dt);
    Ok(datetime_term(p, local_datetime(secs)))
}

/// `erlang:localtime_to_universaltime/1,2` (`IsDst`: `true`, `false` or `undefined`).
#[cfg(not(target_arch = "wasm32"))]
pub fn localtime_to_universaltime(p: &mut Process, x: &[Eterm]) -> BifResult {
    let dt = parse_datetime(x[0]).ok_or_else(Exc::badarg)?;
    let year = i32::try_from(dt[0].checked_sub(1900).ok_or_else(Exc::badarg)?)
        .map_err(|_| Exc::badarg())?;
    let isdst = match x.get(1) {
        None => -1,
        Some(&t) if t == Eterm::UNDEFINED => -1,
        Some(&t) => bool_arg(t)? as i32,
    };
    let mut tm = Tm {
        year,
        mon: (dt[1] - 1) as i32,
        mday: dt[2] as i32,
        hour: dt[3] as i32,
        min: dt[4] as i32,
        sec: dt[5] as i32,
        isdst,
        ..Tm::default()
    };
    // SAFETY: `mktime` normalizes the `struct tm` in place.
    let secs = unsafe { mktime(&mut tm) };
    Ok(datetime_term(p, utc_datetime(secs)))
}

#[cfg(target_arch = "wasm32")]
pub fn localtime_to_universaltime(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(&flag) = x.get(1).filter(|&&flag| flag != Eterm::UNDEFINED) {
        bool_arg(flag)?;
    }
    let dt = parse_datetime(x[0]).ok_or_else(Exc::badarg)?;
    i32::try_from(dt[0].checked_sub(1900).ok_or_else(Exc::badarg)?)
        .map_err(|_| Exc::badarg())?;
    Ok(datetime_term(p, dt))
}

pub fn isatty(_: &mut Process, x: &[Eterm]) -> BifResult {
    let fd = match atom::name(x[0].atom_id()).filter(|_| x[0].is_atom()) {
        Some("stdin") => crate::sys::tty::STDIN_FILENO,
        Some("stdout") => crate::sys::tty::STDOUT_FILENO,
        Some("stderr") => crate::sys::tty::STDERR_FILENO,
        _ => return Err(Exc::badarg()),
    };
    Ok(Eterm::from_bool(unsafe { crate::sys::tty::isatty(fd) } != 0))
}

pub fn bin_is_7bit(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_binary() {
        return Ok(Eterm::FALSE);
    }
    const PART: usize = 1024;
    let size = crate::binary::byte_size(x[0]) as usize;
    let mut at = crate::bif::take_trap::<usize>(p, BIF_IS_7BIT).map_or(0, |at| *at);
    loop {
        let len = PART.min(size - at);
        let ascii = match crate::binary::as_bytes(x[0]) {
            Some(bytes) => bytes[at..at + len].is_ascii(),
            None => crate::bulk::bytes_at(x[0], at, &mut [0; PART][..len]).is_ascii(),
        };
        crate::bif::charge(p, (len / 256) as i64);
        at += len;
        if !ascii || at == size {
            return Ok(Eterm::from_bool(ascii));
        }
        if p.ctx.reds_left <= 0 {
            return Err(crate::bif::set_trap(p, BIF_IS_7BIT, at));
        }
    }
}

// string's parsers consume a numeric prefix and return the exact Erlang tail,
// which can be an improper list. Whole-string BIFs validate their entire input.
fn ascii_head(list: Eterm) -> Option<u8> {
    list.is_cons()
        .then(|| list.head().as_small())
        .flatten()
        .and_then(|value| u8::try_from(value).ok())
}

// OTP's small-integer parsing bound, indexed by radix. The Erlang wrapper
// handles inputs beyond this bound with its separate big-integer algorithm.
const SMALL_DIGITS: [usize; 35] = [
    59, 37, 29, 25, 22, 21, 19, 18, 17, 17, 16, 15, 15, 15, 14, 14, 14, 13, 13, 13, 13, 13, 12, 12,
    12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11,
];

fn small_integer_radix(term: Eterm) -> Option<(u32, usize)> {
    let radix = term.as_small().filter(|r| (2..=36).contains(r))? as u32;
    Some((radix, SMALL_DIGITS[radix as usize - 2]))
}

/// How far the zeros that a number begins with were gone by, in a list or a binary.
pub(crate) struct LeadingZeros {
    pub(crate) rest: Eterm,
    pub(crate) at: usize,
}

/// Goes by the zeros that a number begins with, of which there may be any number, in turns. `next` goes
/// by one, if there is one.
pub(crate) fn skip_zeros(p: &mut Process, first: LeadingZeros, next: fn(&mut LeadingZeros) -> bool) -> Result<LeadingZeros, Exc> {
    use crate::bif::{budget_chunk, set_trap, take_trap, BIF_LEADING_ZEROS};
    let mut zeros = take_trap::<LeadingZeros>(p, BIF_LEADING_ZEROS).map_or(first, |zeros| *zeros);
    let mut steps = 0;
    while next(&mut zeros) {
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_LEADING_ZEROS, zeros));
        }
    }
    Ok(zeros)
}

/// So many bytes at most of a number are read in one go: a text of no more, or the first zeros of a list.
const SHORT: usize = 64;

pub fn binary_to_integer_small(p: &mut Process, args: &[Eterm]) -> BifResult {
    let text = args[0];
    let Some((radix, max)) = small_integer_radix(args[1]).filter(|_| text.is_binary()) else {
        return Ok(Eterm::BADARG);
    };
    if let Some(bytes) = crate::binary::as_bytes(text).filter(|bytes| bytes.len() <= SHORT) {
        return Ok(small_integer(bytes, radix, max));
    }
    let sign = crate::binary::read_byte_at(text, 0).filter(|sign| matches!(sign, b'-' | b'+'));
    let len = crate::binary::byte_size(text) as usize;
    let begin = usize::from(sign.is_some());
    if begin == len {
        return Ok(Eterm::BADARG);
    }
    let begin = skip_zeros(p, LeadingZeros { rest: text, at: begin }, |zeros| {
        let is = crate::binary::read_byte_at(zeros.rest, zeros.at) == Some(b'0');
        zeros.at += usize::from(is);
        is
    })?.at;
    if len - begin > max {
        return Ok(a("big"));
    }
    // The sign, a digit for one of zeros alone, and the others.
    let mut short = [b'0'; SHORT + 2];
    short[0] = sign.unwrap_or(b'+');
    let digits = &mut short[..2 + len - begin];
    crate::binary::read_bytes_range_into(text, begin, &mut digits[2..]);
    Ok(small_integer(digits, radix, max))
}

/// The integer that `text` is, `badarg`, or `big` with more than `max` digits.
fn small_integer(text: &[u8], radix: u32, max: usize) -> Eterm {
    let (negative, digits) = match text {
        [b'-', tail @ ..] => (true, tail),
        [b'+', tail @ ..] => (false, tail),
        slice => (false, slice),
    };
    if digits.is_empty() {
        return Eterm::BADARG;
    }
    let digits = &digits[digits.iter().take_while(|&&byte| byte == b'0').count()..];
    if digits.len() > max {
        return a("big");
    }
    let mut value = 0;
    for &byte in digits {
        let Some(digit) = char::from(byte).to_digit(radix) else {
            return Eterm::BADARG;
        };
        value = value * i64::from(radix) + i64::from(digit);
    }
    Eterm::small(if negative { -value } else { value })
}

pub fn list_to_integer_prefix(p: &mut Process, args: &[Eterm]) -> BifResult {
    let mut rest = args[0];
    if rest.is_nil() {
        return Ok(a("no_integer"));
    }
    if !rest.is_cons() {
        return Ok(a("not_a_list"));
    }
    let Some((radix, max)) = small_integer_radix(args[1]) else {
        return Ok(Eterm::BADARG);
    };
    let negative = ascii_head(rest) == Some(b'-');
    if matches!(ascii_head(rest), Some(b'-' | b'+')) {
        rest = rest.tail();
    }
    let leading_zeroes = ascii_head(rest) == Some(b'0');
    let mut zeros = 0;
    while zeros < SHORT && ascii_head(rest) == Some(b'0') {
        rest = rest.tail();
        zeros += 1;
    }
    if zeros == SHORT {
        rest = skip_zeros(p, LeadingZeros { rest, at: 0 }, |zeros| {
            let is = ascii_head(zeros.rest) == Some(b'0');
            if is {
                zeros.rest = zeros.rest.tail();
            }
            is
        })?.rest;
    }
    let mut count = 0;
    let mut value = 0;
    while let Some(digit) = ascii_head(rest).and_then(|b| char::from(b).to_digit(radix)) {
        if count == max {
            return Ok(a("big"));
        }
        value = value * i64::from(radix) + i64::from(digit);
        rest = rest.tail();
        count += 1;
    }
    if count == 0 && (!leading_zeroes || rest.is_cons() && !rest.head().is_small()) {
        return Ok(a("no_integer"));
    }
    let value = Eterm::small(if negative { -value } else { value });
    Ok(heap::make_tuple(p, &[value, rest]))
}

pub fn list_to_float_prefix(p: &mut Process, x: &[Eterm]) -> BifResult {
    let list = x[0];
    if !list.is_list() {
        return Ok(heap::make_tuple(p, &[Eterm::ERROR, a("not_a_list")]));
    }
    Ok(match crate::bif::float_prefix(p, list)? {
        Some((value, rest)) => {
            let value = heap::make_float(p, value);
            heap::make_tuple(p, &[value, rest])
        }
        None => heap::make_tuple(p, &[Eterm::ERROR, a("no_float")]),
    })
}

// ------------------------------------------------------------------------------------------
// Terms
// ------------------------------------------------------------------------------------------

struct TermText {
    printer: Printer,
    list: heap::ListBuilder,
}

pub fn term_to_string(p: &mut Process, args: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_TERM_TEXT};
    let limit = if args[1] == Eterm::UNDEFINED {
        i32::MAX as usize
    } else {
        args[1]
            .as_small()
            .filter(|&limit| (2..i64::from(i32::MAX)).contains(&limit))
            .ok_or_else(Exc::badarg)? as usize
    };
    let mut text = take_trap::<TermText>(p, BIF_TERM_TEXT).map_or_else(
        || TermText { printer: Printer::new(args[0], Style::Limited, Some(limit)), list: heap::ListBuilder::new() },
        |text| *text,
    );
    let TermText { printer, list } = &mut text;
    let done = printer.turn(p, |p, text| {
        list.extend_bytes(p, text);
        text.clear();
    });
    if done { Ok(text.list.finish(Eterm::NIL)) } else { Err(set_trap(p, BIF_TERM_TEXT, text)) }
}

pub fn term_type(_: &mut Process, args: &[Eterm]) -> BifResult {
    let term = args[0];
    let name = if term.is_small() {
        "fixnum"
    } else if term.is_atom() {
        "atom"
    } else if term.is_local_pid() {
        "pid"
    } else if term.is_local_port() {
        "port"
    } else if term.is_cons() {
        "list"
    } else if term.is_nil() {
        "nil"
    } else if term.is_boxed() {
        match term.subtag() {
            abi::HDR_TUPLE => "tuple",
            abi::HDR_FUN => "fun",
            abi::HDR_EXPORT => "export",
            abi::HDR_MAP => crate::map::term_type(term),
            abi::HDR_REFC_BIN => "refc_binary",
            abi::HDR_HEAP_BIN => "heap_binary",
            abi::HDR_SUB_BIN => "sub_binary",
            abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG => "bignum",
            abi::HDR_REF | abi::HDR_RESOURCE_BIN => "reference",
            abi::HDR_EXT_REF => "external_reference",
            abi::HDR_EXT_PID => "external_pid",
            abi::HDR_EXT_PORT => "external_port",
            abi::HDR_FLOAT => "hfloat",
            abi::HDR_NATIVE_RECORD => "record",
            _ => return Err(Exc::badarg()),
        }
    } else {
        return Err(Exc::badarg());
    };
    Ok(a(name))
}

/// `erlang:is_integer(Term, LB, UB)` (OTP 29 guard BIF).
pub fn is_integer3(_: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[1].is_integer() || !x[2].is_integer() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::from_bool(
        x[0].is_integer()
            && term::cmp(x[1], x[0]) != core::cmp::Ordering::Greater
            && term::cmp(x[0], x[2]) != core::cmp::Ordering::Greater,
    ))
}

/// `erlang:delete_element(Index, Tuple)`.
pub fn delete_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (i, t) = (x[0].as_small(), x[1]);
    if !t.is_tuple() {
        return Err(Exc::badarg());
    }
    let e = t.tuple_elems();
    let i = i
        .filter(|i| (1..=e.len() as i64).contains(i))
        .ok_or_else(Exc::badarg)? as usize;
    crate::bif::Splice { from: e, at: i - 1, skip: 1, new: None }.copy(p)
}

/// `erlang:insert_element(Index, Tuple, Term)`.
pub fn insert_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (i, t) = (x[0].as_small(), x[1]);
    if !t.is_tuple() {
        return Err(Exc::badarg());
    }
    let e = t.tuple_elems();
    if e.len() >= crate::bif::MAX_TUPLE_ARITY {
        return Err(Exc::badarg());
    }
    let i = i
        .filter(|i| (1..=e.len() as i64 + 1).contains(i))
        .ok_or_else(Exc::badarg)? as usize;
    crate::bif::Splice { from: e, at: i - 1, skip: 0, new: Some(x[2]) }.copy(p)
}

/// `maps:from_keys(Keys, Value)`.
pub fn maps_from_keys(p: &mut Process, x: &[Eterm]) -> BifResult {
    if p.trap.is_none() {
        let mut few = [(Eterm::NIL, x[1]); map::FLAT_MAX];
        let (mut rest, mut len) = (x[0], 0);
        while rest.is_cons() && len < few.len() {
            few[len].0 = rest.head();
            (rest, len) = (rest.tail(), len + 1);
        }
        if rest.is_nil() {
            if let Some(map) = map::flat_from_pairs(p, &mut Glance::new(), &few[..len]) {
                return Ok(map);
            }
        }
    }
    crate::bif::map_of_keys(p, x[0], x[1])
}

/// `erlang:bitstring_to_list/1`: the bytes, then the trailing bits as a bitstring.
pub fn bitstring_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    let t = x[0];
    crate::bif::bytes_to_list(p, t, |p| {
        if !t.is_bitstring() {
            return Err(Exc::badarg());
        }
        let bits = crate::binary::bit_size(t);
        let full = (bits / 8) as usize;
        let tail = match (bits % 8) as u32 {
            0 => Eterm::NIL,
            r => {
                let (base, off, _) = crate::binary::parts(t);
                let mut w = crate::binary::BitWriter::default();
                w.put_bits(crate::binary::read_bits(base, off + bits - u64::from(r), r), r);
                let b = w.finish(p);
                heap::make_list(p, &[b])
            }
        };
        Ok((0, full, tail))
    })
}

/// `binary:referenced_byte_size(Binary)`: size of the buffer the binary points into.
pub fn referenced_byte_size(_: &mut Process, x: &[Eterm]) -> BifResult {
    let t = x[0];
    if !t.is_bitstring() {
        return Err(Exc::badarg());
    }
    let (t, _) = crate::binary::unwrap_root(t);
    let n = if t.subtag() == abi::HDR_REFC_BIN {
        let rc = t.word(1) as *const crate::binary::RcBinary;
        // SAFETY: a live refc binary term keeps its payload alive.
        unsafe { (*rc).used.load(std::sync::atomic::Ordering::Acquire) as u64 }
    } else {
        crate::binary::bit_size(t) / 8
    };
    Ok(Eterm::small(n as i64))
}

/// `erlang:term_to_iovec/1,2`: `[term_to_binary(Term, Opts)]`.
pub fn term_to_iovec(p: &mut Process, x: &[Eterm]) -> BifResult {
    let b = crate::bif_ext::term_to_binary(p, x)?;
    Ok(heap::make_list(p, &[b]))
}

/// `erlang:external_size/1,2`.
pub fn external_size(p: &mut Process, x: &[Eterm]) -> BifResult {
    let b = crate::bif_ext::term_to_binary(p, x)?;
    Ok(Eterm::small(crate::binary::byte_size(b) as i64))
}

// ------------------------------------------------------------------------------------------
// Checksums
// ------------------------------------------------------------------------------------------

/// IEEE 802.3 CRC-32 (zlib `crc32`).
pub use zlib_rs::crc32::crc32 as crc32_update;

/// RFC 1950 Adler-32 (zlib `adler32`).
pub fn adler32_update(adler: u32, data: &[u8]) -> u32 {
    if data.is_empty() {
        return adler;
    }
    // Erlang accepts any u32 seed. Normalize both sums before the library's
    // chunked implementation, which assumes each is below the modulus.
    const MOD: u32 = 65_521;
    let sum1 = (adler & 0xffff) % MOD;
    let sum2 = (adler >> 16) % MOD;
    zlib_rs::adler32::adler32(sum2 << 16 | sum1, data)
}

/// The `OldCrc` / `OldAdler` argument: an integer in `0..2^32`.
fn checksum_arg(t: Eterm) -> Result<u32, Exc> {
    t.as_small()
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(Exc::badarg)
}

enum Digest {
    Crc32(u32),
    Adler32(u32),
    Md5(crate::dist::md5::Context),
    /// The same, to go on with later.
    Md5Part(crate::dist::md5::Context),
}

impl Digest {
    fn update(&mut self, bytes: &[u8]) {
        match self {
            Self::Crc32(value) => *value = crc32_update(*value, bytes),
            Self::Adler32(value) => *value = adler32_update(*value, bytes),
            Self::Md5(ctx) | Self::Md5Part(ctx) => ctx.update(bytes),
        }
    }

    fn finish(self, p: &mut Process) -> Eterm {
        match self {
            Self::Crc32(value) | Self::Adler32(value) => Eterm::small(i64::from(value)),
            Self::Md5(ctx) => heap::make_binary(p, &ctx.finish()),
            Self::Md5Part(ctx) => heap::make_binary(p, &ctx.encode()),
        }
    }
}

/// Bytes of a binary consumed per reduction by [`IodataWalk`].
pub(crate) const IODATA_BYTES_PER_RED: usize = 256;

/// A preemptible walk over iodata (bytes, binaries and nested lists, binary tails
/// included) that charges reductions as it goes: the engine of the checksum BIFs and of
/// the Wasm `crypto` subset.
pub(crate) struct IodataWalk {
    // Process-owned terms, pinned by the trap between slices.
    current: Eterm,
    tails: Vec<Eterm>,
    offset: usize,
}

impl IodataWalk {
    pub(crate) fn new(data: Eterm) -> Self {
        Self {
            current: data,
            tails: Vec::new(),
            offset: 0,
        }
    }

    /// Feeds the bytes to `sink` until the data ends (`Ok(true)`) or the slice runs out
    /// of reductions with data left (`Ok(false)`, the caller traps). Anything that is not
    /// iodata raises `badarg`.
    pub(crate) fn run(
        &mut self,
        p: &mut Process,
        sink: &mut dyn FnMut(&[u8]),
    ) -> Result<bool, Exc> {
        use crate::bif::{budget_chunk, charge};
        use crate::binary;

        let mut bytes = [0; IODATA_BYTES_PER_RED];
        let mut used = 0;
        let mut steps = 0;
        loop {
            let current = self.current;
            if current.is_nil() {
                let Some(tail) = self.tails.pop() else {
                    sink(&bytes[..used]);
                    return Ok(true);
                };
                self.current = tail;
                continue;
            }
            let exhausted = if current.is_cons() {
                let head = current.head();
                self.current = current.tail();
                if let Some(byte) = head.as_small() {
                    bytes[used] = u8::try_from(byte).map_err(|_| Exc::badarg())?;
                    used += 1;
                    if used == bytes.len() {
                        sink(&bytes);
                        used = 0;
                    }
                } else if !head.is_nil() {
                    if !self.current.is_nil() {
                        self.tails.push(self.current);
                    }
                    self.current = head;
                }
                budget_chunk(p, &mut steps)
            } else if current.is_binary() {
                sink(&bytes[..used]);
                used = 0;
                let size = binary::byte_size(current) as usize;
                let end = (self.offset + IODATA_BYTES_PER_RED).min(size);
                if let Some(data) = binary::as_bytes(current) {
                    sink(&data[self.offset..end]);
                } else {
                    let chunk = &mut bytes[..end - self.offset];
                    binary::read_bytes_range_into(current, self.offset, chunk);
                    sink(chunk);
                }
                self.offset = end;
                if end == size {
                    self.current = Eterm::NIL;
                    self.offset = 0;
                }
                charge(p, 1);
                p.ctx.reds_left <= 0
            } else {
                return Err(Exc::badarg());
            };
            if exhausted && (!self.current.is_nil() || !self.tails.is_empty()) {
                sink(&bytes[..used]);
                return Ok(false);
            }
        }
    }
}

struct ChecksumState {
    digest: Digest,
    walk: IodataWalk,
}

fn checksum(p: &mut Process, data: Eterm, digest: Digest) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_CHECKSUM};

    let mut state = take_trap::<ChecksumState>(p, BIF_CHECKSUM)
        .map(|state| *state)
        .unwrap_or(ChecksumState {
            digest,
            walk: IodataWalk::new(data),
        });
    let ChecksumState { digest, walk } = &mut state;
    if walk.run(p, &mut |bytes| digest.update(bytes))? {
        return Ok(state.digest.finish(p));
    }
    Err(set_trap(p, BIF_CHECKSUM, state))
}

fn seeded_checksum(
    p: &mut Process,
    args: &[Eterm],
    initial: u32,
    digest: fn(u32) -> Digest,
) -> BifResult {
    match args {
        [data] => checksum(p, *data, digest(initial)),
        [seed, data] => checksum(p, *data, digest(checksum_arg(*seed)?)),
        _ => Err(Exc::badarg()),
    }
}

/// `erlang:crc32/1,2`.
pub fn crc32(p: &mut Process, x: &[Eterm]) -> BifResult {
    seeded_checksum(p, x, 0, Digest::Crc32)
}

/// `erlang:adler32/1,2`.
pub fn adler32(p: &mut Process, x: &[Eterm]) -> BifResult {
    seeded_checksum(p, x, 1, Digest::Adler32)
}

/// `erlang:md5/1` (RFC 1321, `dist::md5`).
pub fn md5(p: &mut Process, x: &[Eterm]) -> BifResult {
    checksum(p, x[0], Digest::Md5(crate::dist::md5::Context::new()))
}

pub fn md5_init(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(heap::make_binary(
        p,
        &crate::dist::md5::Context::new().encode(),
    ))
}

fn md5_context(arg: Eterm) -> Result<crate::dist::md5::Context, Exc> {
    // One of another size is none, and not looked at.
    if !arg.is_binary() || crate::binary::byte_size(arg) as usize != crate::dist::md5::Context::SIZE {
        return Err(Exc::badarg());
    }
    crate::dist::md5::Context::decode(&crate::binary::borrow_or_pack(arg)).ok_or_else(Exc::badarg)
}

pub fn md5_update(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut context = md5_context(x[0])?;
    // What takes no turn of its own is not walked through.
    match crate::binary::as_bytes(x[1]) {
        Some(bytes) if bytes.len() <= IODATA_BYTES_PER_RED => {
            context.update(bytes);
            Ok(heap::make_binary(p, &context.encode()))
        }
        _ => checksum(p, x[1], Digest::Md5Part(context)),
    }
}

pub fn md5_final(p: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(heap::make_binary(p, &md5_context(x[0])?.finish()))
}

fn checksum_combine(x: &[Eterm], combine: fn(u32, u32, u64) -> u32) -> BifResult {
    let len = Int::from_term(x[2])
        .and_then(|value| value.to_i64())
        .and_then(|value| u32::try_from(value).ok())
        .ok_or_else(Exc::badarg)?;
    let value = combine(checksum_arg(x[0])?, checksum_arg(x[1])?, u64::from(len));
    Ok(Eterm::small(i64::from(value)))
}

pub fn crc32_combine(_: &mut Process, x: &[Eterm]) -> BifResult {
    checksum_combine(x, zlib_rs::crc32::crc32_combine)
}

pub fn adler32_combine(_: &mut Process, x: &[Eterm]) -> BifResult {
    // ERTS answers the first checksum for an empty second part, whatever the second one is.
    checksum_combine(x, |a, b, len| if len == 0 { a } else { zlib_rs::adler32::adler32_combine(a, b, len) })
}

pub fn warning_map(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(a("warning"))
}

/// Names in the BIF table that OTP 29 defines in Erlang (`erlang.erl` calls
/// `erts_internal:system_monitor/1,3`): beamrt runs them as builtins, but
/// `erlang:is_builtin/3` answers `false` for them, as OTP 29.1.2 does.
pub const OTP_ERLANG_WRAPPERS: [(&str, &str, u32); 3] = [
    ("erlang", "system_monitor", 0),
    ("erlang", "system_monitor", 1),
    ("erlang", "system_monitor", 2),
];

pub fn is_builtin(_: &mut Process, x: &[Eterm]) -> BifResult {
    let [module, function, arity] = [x[0], x[1], x[2]];
    if !module.is_atom() || !function.is_atom() || !arity.is_small() {
        return Err(Exc::badarg());
    }
    let n = arity.small_value();
    let builtin = match (atom::name(module.atom_id()), atom::name(function.atom_id())) {
        (Some(module), Some(function)) if (0..=255).contains(&n) => {
            beamc_core::ssa::bifs::is_otp_bif(module, function, n as u32)
                && !OTP_ERLANG_WRAPPERS.contains(&(module, function, n as u32))
        }
        _ => false,
    };
    Ok(Eterm::from_bool(builtin))
}

pub fn bump_reductions(p: &mut Process, x: &[Eterm]) -> BifResult {
    let count = x[0]
        .as_small()
        .filter(|&n| n >= 0)
        .ok_or_else(Exc::badarg)?;
    crate::bif::charge(p, count.min(abi::CONTEXT_REDS));
    Ok(Eterm::TRUE)
}

pub fn now(p: &mut Process, _: &[Eterm]) -> BifResult {
    use std::sync::atomic::{AtomicU64, Ordering};
    static LAST: AtomicU64 = AtomicU64::new(0);
    let wall = (now_ns().max(0) / 1000) as u64;
    let micros = LAST.update(Ordering::Relaxed, Ordering::Relaxed, |last| {
        wall.max(last.saturating_add(1))
    });
    let micros = wall.max(micros.saturating_add(1));
    Ok(heap::make_tuple(
        p,
        &heap::timestamp_parts(i128::from(micros)).map(Eterm::small),
    ))
}

// ------------------------------------------------------------------------------------------
// Code, funs, processes
// ------------------------------------------------------------------------------------------

/// `erlang:make_fun(Module, Function, Arity)`: an external fun.
pub fn make_fun(p: &mut Process, x: &[Eterm]) -> BifResult {
    let arity = x[2].as_small().filter(|n| (0..=255).contains(n));
    match arity {
        Some(n) if x[0].is_atom() && x[1].is_atom() => {
            Ok(heap::make_export(p, x[0], x[1], n as u32))
        }
        _ => Err(Exc::badarg()),
    }
}

/// A local fun's descriptor and environment (free variables).
type LocalFun = (&'static term::FunEntry, &'static [u64]);

/// `(module, name, arity, local part)` of a fun (`None`: an external fun).
fn fun_parts(f: Eterm) -> Option<(Eterm, Eterm, u32, Option<LocalFun>)> {
    if !f.is_fun() {
        return None;
    }
    if f.subtag() == abi::HDR_EXPORT {
        return Some((
            f.word_term(0),
            f.word_term(1),
            f.word_term(2).small_value() as u32,
            None,
        ));
    }
    // SAFETY: local funs point at an interned, leaked `FunEntry`.
    let fe = unsafe { &*(f.word(0) as *const term::FunEntry) };
    let env = &f.payload()[1..];
    Some((Eterm(fe.module), Eterm(fe.name), fe.arity, Some((fe, env))))
}

fn fun_item(p: &mut Process, f: Eterm, item: Eterm) -> Result<Eterm, Exc> {
    let (m, name, arity, local) = fun_parts(f).ok_or_else(Exc::badarg)?;
    let val = match atom::name(item.atom_id()).filter(|_| item.is_atom()) {
        Some("type") => a(if local.is_some() { "local" } else { "external" }),
        Some("module") => m,
        Some("name") => name,
        Some("arity") => Eterm::small(arity as i64),
        Some("env") => {
            let env: Vec<Eterm> = local
                .map(|(_, e)| e.iter().map(|&w| Eterm(w)).collect())
                .unwrap_or_default();
            heap::make_list(p, &env)
        }
        Some("pid") => match local {
            Some(_) => p.scope.init(),
            None => Eterm::UNDEFINED,
        },
        Some("index") => match local {
            Some((fe, _)) => {
                let index = crate::program::local_fun(fe.code(), fe.num_free)
                    .map_or(fe.index, |fun| fun.old_index);
                Eterm::small(index as i64)
            }
            None => Eterm::UNDEFINED,
        },
        Some("new_index") => match local {
            Some((fe, _)) => Eterm::small(fe.index as i32 as i64),
            None => Eterm::UNDEFINED,
        },
        Some("uniq") => match local {
            Some((fe, _)) => Eterm::small(fe.uniq as i32 as i64),
            None => Eterm::UNDEFINED,
        },
        Some("new_uniq") => match local {
            Some((entry, _)) => {
                let reflection = (entry.code() != 0)
                    .then(|| crate::program::module_reflection(m.atom_id()))
                    .flatten();
                let digest = reflection.map(|data| *data.md5()).unwrap_or_else(|| {
                    let id = format!("{m}:{name}/{arity}");
                    crate::dist::md5::md5(id.as_bytes())
                });
                heap::make_binary(p, &digest)
            }
            None => Eterm::UNDEFINED,
        },
        Some("refc") => match local {
            Some(_) => Eterm::small(1),
            None => Eterm::UNDEFINED,
        },
        _ => return Err(Exc::badarg()),
    };
    Ok(heap::make_tuple(p, &[item, val]))
}

/// `erlang:fun_info/1,2`.
pub fn fun_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x.len() == 2 {
        return fun_item(p, x[0], x[1]);
    }
    // erlang.erl: `[type, env, arity, name, uniq, index, new_uniq, new_index, module, pid]`
    // accumulated in reverse, `undefined` items dropped.
    let keys = [
        "type",
        "env",
        "arity",
        "name",
        "uniq",
        "index",
        "new_uniq",
        "new_index",
        "module",
        "pid",
    ];
    let mut out = Vec::with_capacity(keys.len());
    for k in keys.iter().rev() {
        let item = fun_item(p, x[0], a(k))?;
        if item.tuple_elems()[1] != Eterm::UNDEFINED {
            out.push(item);
        }
    }
    Ok(heap::make_list(p, &out))
}

/// `erlang:fun_info_mfa/1`.
pub fn fun_info_mfa(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (m, f, arity, _) = fun_parts(x[0]).ok_or_else(Exc::badarg)?;
    Ok(heap::make_tuple(p, &[m, f, Eterm::small(arity as i64)]))
}

/// `pid_to_list/1`, `port_to_list/1`, `ref_to_list/1`, `fun_to_list/1`: the printed form.
fn printed(p: &mut Process, t: Eterm, ok: bool) -> BifResult {
    if !ok {
        return Err(Exc::badarg());
    }
    let text = Printer::new(t, Style::Plain, None).whole();
    Ok(heap::make_charlist(p, std::str::from_utf8(&text).map_err(|_| Exc::badarg())?))
}

pub fn pid_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    printed(p, x[0], x[0].is_pid())
}

pub fn port_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    printed(p, x[0], x[0].is_port())
}

pub fn ref_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(resource) = x[0].resource_ref() {
        unsafe { crate::nif::resource::serial_id(resource) };
    }
    printed(p, x[0], x[0].is_ref())
}

fn local_id_parts(term: Eterm, tag: &str) -> Result<Vec<u64>, Exc> {
    let text = crate::bif::text_of(term)
        .filter(|_| term.is_list())
        .ok_or_else(Exc::badarg)?;
    let body = text
        .strip_prefix(tag)
        .and_then(|s| s.strip_suffix('>'))
        .and_then(|s| s.strip_prefix("0."))
        .ok_or_else(Exc::badarg)?;
    body.split('.')
        .map(|part| {
            if part.is_empty() || !part.bytes().all(|c| c.is_ascii_digit()) {
                return Err(Exc::badarg());
            }
            part.parse::<u64>().map_err(|_| Exc::badarg())
        })
        .collect()
}

pub fn list_to_port(_: &mut Process, x: &[Eterm]) -> BifResult {
    match local_id_parts(x[0], "#Port<")?.as_slice() {
        [id] if *id < (1u64 << (64 - abi::IMMED2_SHIFT)) => Ok(Eterm::from_port(*id)),
        _ => Err(Exc::badarg()),
    }
}

/// `erlang:list_to_ref/1` of a local reference, as OTP 29.1.2: `"#Ref<0.A.B.C>"`, or the five
/// numbers of a reference to a process, whose first two it drops; every number a 32-bit word,
/// `C` below 2^18. `A` below 2^14 packs into the 64-bit id `format_ref` prints; a larger `A`
/// (as in every reference OTP makes) is the word reference `[C, B, A]`, which prints back the same.
pub fn list_to_ref(p: &mut Process, x: &[Eterm]) -> BifResult {
    let parts = local_id_parts(x[0], "#Ref<")?;
    if parts.iter().any(|&w| w > u64::from(u32::MAX)) {
        return Err(Exc::badarg());
    }
    match parts.as_slice() {
        [high, mid, low] | [_, _, high, mid, low] if *low < (1 << 18) && *high >= (1 << 14) => {
            Ok(term::make_local_ref_words(p, &[*low as u32, *mid as u32, *high as u32]))
        }
        [high, mid, low] | [_, _, high, mid, low] if *low < (1 << 18) => {
            let id = (high << 50) | (mid << 18) | low;
            let Some(resource) = crate::nif::resource::acquire_ref(id) else {
                return Ok(heap::make_ref(p, id, 0));
            };
            unsafe {
                let term = crate::nif_bridge::make_resource(p, resource);
                crate::nif::resource::release(resource);
                Ok(term)
            }
        }
        _ => Err(Exc::badarg()),
    }
}

pub fn fun_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    printed(p, x[0], x[0].is_fun())
}

/// `erlang:list_to_pid/1` of a local pid `"<0.N.S>"`, as OTP 29.1.2: `N` below 2^28
/// (OTP's internal pid number width) and `S` any serial the local pid payload holds
/// (`Eterm::pid_id` keeps `N` in the low 32 bits and `S` above, as `pid_to_list` prints it).
pub fn list_to_pid(_: &mut Process, x: &[Eterm]) -> BifResult {
    const PID_NUMBER_LIMIT: u64 = 1 << 28;
    const PID_SERIAL_LIMIT: u64 = 1 << (64 - abi::IMMED2_SHIFT - 32);
    match local_id_parts(x[0], "<")?.as_slice() {
        [n, s] if *n < PID_NUMBER_LIMIT && *s < PID_SERIAL_LIMIT => {
            Ok(Eterm::from_pid(s << 32 | n))
        }
        _ => Err(Exc::badarg()),
    }
}

/// `erlang:monitor(Type, Item, Options)`: `{alias, Mode}`, `{tag, Tag}` and `priority`.
pub fn monitor3(p: &mut Process, x: &[Eterm]) -> BifResult {
    let time_offset = x[0] == a("time_offset") && x[1] == a("clock_service");
    let process = x[0] == a("process") && scheduler::is_process_monitor_target(x[1]);
    let port = x[0] == a("port") && x[1].is_local_port();
    if !time_offset && !process && !port {
        return Err(Exc::badarg());
    }
    let MonitorOptions { alias, tag, priority } = fold_options(p, x[2], MonitorOptions::default(), |options, o, _| options.take(o))?;
    let mref = if time_offset {
        scheduler::monitor_time_offset(p, tag, priority)
    } else {
        scheduler::monitor_tagged(p, x[1], tag, priority)
    };
    if let Some(mode) = alias {
        scheduler::install_monitor_alias(p, mref.word(0), mode, priority);
    }
    Ok(mref)
}

/// The options of `monitor/3`.
#[derive(Default)]
pub(crate) struct MonitorOptions {
    pub alias: Option<AliasMode>,
    pub tag: Option<Eterm>,
    pub priority: bool,
}

impl Fold for MonitorOptions {
    const ID: usize = crate::bif::BIF_MONITOR_OPTIONS;
}

impl MonitorOptions {
    /// All of a list that another node sent, or that is sent to it.
    pub(crate) fn of(options: Eterm) -> Result<Self, Exc> {
        let mut all = Self::default();
        list(options)?.into_iter().try_for_each(|o| all.take(o))?;
        Ok(all)
    }

    pub(crate) fn take(&mut self, o: Eterm) -> Result<(), Exc> {
        if o == a("priority") {
            self.priority = true;
            return Ok(());
        }
        match pair(o) {
            Some((k, v)) if k == a("alias") => {
                self.alias = Some(match atom::name(v.atom_id()).filter(|_| v.is_atom()) {
                    Some("explicit_unalias") => AliasMode::ExplicitUnalias,
                    Some("demonitor") => AliasMode::Demonitor,
                    Some("reply_demonitor") => AliasMode::ReplyDemonitor,
                    _ => return Err(Exc::badarg()),
                });
            }
            Some((k, v)) if k == a("tag") => self.tag = Some(v),
            _ => return Err(Exc::badarg()),
        }
        Ok(())
    }
}

fn timer_reply(p: &mut Process, tag: &str, tref: Eterm, res: Eterm) {
    let msg = heap::make_tuple(p, &[a(tag), tref, res]);
    let me = p.pid();
    let _ = scheduler::send(Some(p), me, msg, false);
}

/// `erlang:cancel_timer/2`.
pub fn cancel_timer2(p: &mut Process, x: &[Eterm]) -> BifResult {
    let id = crate::bif::timer_id(x[0])?;
    let [async_, info] = option_switches(p, x[1], [(crate::atom!("async"), false), (crate::atom!("info"), true)])?;
    let res = match id.and_then(scheduler::cancel_timer) {
        Some(ms) => Eterm::small(ms as i64),
        None => Eterm::FALSE,
    };
    match (async_, info) {
        (true, true) => {
            timer_reply(p, "cancel_timer", x[0], res);
            Ok(Eterm::OK)
        }
        (false, true) => Ok(res),
        _ => Ok(Eterm::OK),
    }
}

/// `erlang:read_timer/2`.
pub fn read_timer2(p: &mut Process, x: &[Eterm]) -> BifResult {
    let id = crate::bif::timer_id(x[0])?;
    let [async_] = option_switches(p, x[1], [(crate::atom!("async"), false)])?;
    let res = match id.and_then(scheduler::read_timer) {
        Some(ms) => Eterm::small(ms as i64),
        None => Eterm::FALSE,
    };
    if async_ {
        timer_reply(p, "read_timer", x[0], res);
        return Ok(Eterm::OK);
    }
    Ok(res)
}

/// `{abs, Bool}` of `send_after/4` / `start_timer/4`: the relative time in ms.
fn timer_time(p: &mut Process, t: Eterm, opts: Eterm) -> Result<Eterm, Exc> {
    let [abs] = option_switches(p, opts, [(crate::atom!("abs"), false)])?;
    let ms = t.as_small().ok_or_else(Exc::badarg)?;
    if !abs {
        return Ok(t);
    }
    // Absolute Erlang monotonic time in ms: counted from the clock the timer's time is counted from
    // (`now_ms_up`), but not over (0) while it is still to come. (Wasm's `now_ms` is the host's, which
    // need not start with the runtime.)
    let now = scheduler::runtime().start.elapsed().as_millis() as i64;
    let up = if cfg!(target_arch = "wasm32") { now } else { scheduler::runtime().now_ms_up() as i64 };
    Ok(Eterm::small(if ms <= now { 0 } else { ms.saturating_sub(up).max(1) }))
}

/// `erlang:send_after/4`.
pub fn send_after4(p: &mut Process, x: &[Eterm]) -> BifResult {
    let t = timer_time(p, x[0], x[3])?;
    crate::bif::b_send_after(p, &[t, x[1], x[2]])
}

/// `erlang:start_timer/4`.
pub fn start_timer4(p: &mut Process, x: &[Eterm]) -> BifResult {
    let t = timer_time(p, x[0], x[3])?;
    crate::bif::b_start_timer(p, &[t, x[1], x[2]])
}

// ------------------------------------------------------------------------------------------
// Distribution (beamrt programs are never distributed: `node()` is `nonode@nohost`)
// ------------------------------------------------------------------------------------------

/// `erlang:nodes/0,1`.
pub fn nodes(p: &mut Process, x: &[Eterm]) -> BifResult {
    let this = match x.first() {
        None => false,
        Some(&arg) => {
            let names = ["visible", "hidden", "connected", "this", "known"].map(a);
            let kinds = if arg.is_atom() { heap::make_list(p, &[arg]) } else { arg };
            let [.., this, known] = option_flags(p, kinds, names)?;
            this || known
        }
    };
    let nodes = if this {
        vec![term::local_node()]
    } else {
        vec![]
    };
    Ok(heap::make_list(p, &nodes))
}

/// `erlang:monitor_node/2,3`.
pub fn monitor_node(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(&opts) = x.get(2) {
        if list(opts)?.iter().any(|o| *o != a("allow_passive_connect")) {
            return Err(Exc::badarg());
        }
    }
    let node = x[0];
    if !node.is_atom() {
        return Err(Exc::badarg());
    }
    let alive = term::local_node() != a("nonode@nohost");
    if node != a("nonode@nohost") && !alive {
        return Err(Exc::error(a("notalive")));
    }
    if bool_arg(x[1])? && node != term::local_node() {
        // No connection can be set up: the node is down at once.
        let msg = heap::make_tuple(p, &[a("nodedown"), node]);
        let me = p.pid();
        let _ = scheduler::send(Some(p), me, msg, false);
    }
    Ok(Eterm::TRUE)
}

// ------------------------------------------------------------------------------------------
// Runtime services
// ------------------------------------------------------------------------------------------

fn init_flags() -> Vec<(&'static str, Vec<String>)> {
    let mut flags = vec![("mode", vec!["embedded".into()]), ("noshell", vec![])];
    if let Some(root) = crate::code_reg::root_dir() {
        flags.push(("root", vec![root.to_string_lossy().into_owned()]));
    }
    if let Some(bindir) = crate::code_reg::bindir() {
        flags.push(("bindir", vec![bindir.to_string_lossy().into_owned()]));
    }
    if let Ok(home) = std::env::var("HOME") {
        flags.push(("home", vec![home]));
    }
    if let Some(program) = std::env::args_os().next() {
        flags.push(("progname", vec![program.to_string_lossy().into_owned()]));
    }
    flags
}

/// The command line of an executable whose entry is OTP's `init:boot/1`, with what the
/// `erl` launcher gives the emulator when the caller did not: `-root` and `-bindir`.
/// `init` refuses to boot without them, and with them it boots `$ROOT/bin/start.boot`
/// unless `-boot` names another script: an executable that carries its release tree
/// boots from itself with no argument at all.
///
/// After them come the arguments the executable was built with (`beamc --boot-arg`), then
/// the command line. A command line that begins with a plain argument (`app version`)
/// would be read as one more value of the flag before it, so `--` is put in between: for
/// `init`, what follows `--` up to the next flag are plain arguments.
pub fn default_otp_boot_args(args: Vec<String>) -> Vec<String> {
    let built_in = BOOT_ARGS.get().map_or(&[][..], Vec::as_slice);
    match crate::code_reg::root_dir() {
        Some(root) => {
            let code_dirs = crate::code_reg::embedded_code_dirs();
            otp_boot_args(root, crate::code_reg::bindir(), &code_dirs, built_in, args)
        }
        None => args,
    }
}

/// The arguments the executable was built with (its bundle's `--boot-arg`s).
static BOOT_ARGS: std::sync::OnceLock<Vec<&'static str>> = std::sync::OnceLock::new();

pub(crate) fn set_boot_args(args: impl IntoIterator<Item = &'static str>) {
    let _ = BOOT_ARGS.set(args.into_iter().collect());
}

/// `args` after `-root` and `-bindir` for a release at `root` (its ERTS programs in
/// `bindir`, else `<root>/bin`), each only when neither `built_in` nor `args` gives it,
/// then `-pz` with `code_dirs` (the executable's own applications when the release is
/// one on disk: last on the code path, after its `lib` and `ERL_LIBS`), and after the
/// `built_in` arguments.
///
/// What follows `-extra` is the program's own, also what looks like a flag: a `-root`
/// there is not init's. A `--` does not end init's flags, it only begins plain arguments
/// up to the next flag; one is put before a part that begins with a plain argument, which
/// would otherwise be one more value of the flag before it. After a built-in `-extra`
/// everything is plain already, and a `--` would be one of the plain arguments.
fn otp_boot_args(
    root: &std::path::Path,
    bindir: Option<&std::path::Path>,
    code_dirs: &[String],
    built_in: &[&str],
    mut args: Vec<String>,
) -> Vec<String> {
    let built_in_extra = built_in.contains(&"-extra");
    let given = |flag: &str| {
        let ours = built_in.iter().take_while(|arg| **arg != "-extra");
        // The command line's flags count only when init reads them as flags.
        let theirs = args
            .iter()
            .take_while(|arg| !built_in_extra && *arg != "-extra");
        ours.copied().chain(theirs.map(String::as_str)).any(|arg| arg == flag)
    };
    let plain = |arg: &str| !arg.starts_with('-');
    let mut all = Vec::new();
    if !given("-root") {
        all.extend(["-root".into(), root.to_string_lossy().into_owned()]);
    }
    if !given("-bindir") {
        let bindir = bindir.map_or_else(|| root.join("bin"), std::path::Path::to_path_buf);
        all.extend(["-bindir".into(), bindir.to_string_lossy().into_owned()]);
    }
    if !code_dirs.is_empty() {
        all.push("-pz".into());
        all.extend(code_dirs.iter().cloned());
    }
    if !all.is_empty() && built_in.first().is_some_and(|first| plain(first)) {
        all.push("--".into());
    }
    all.extend(built_in.iter().map(|arg| arg.to_string()));
    if !all.is_empty() && !built_in_extra && args.first().is_some_and(|first| plain(first)) {
        all.push("--".into());
    }
    all.append(&mut args);
    all
}

#[cfg(test)]
mod otp_boot_args_tests {
    use super::otp_boot_args;
    use std::path::Path;

    fn args(list: &[&str]) -> Vec<String> {
        list.iter().map(|arg| arg.to_string()).collect()
    }

    #[test]
    fn root_and_bindir_are_given_only_when_the_command_line_has_none() {
        let root = Path::new("/__beamrt__");
        assert_eq!(
            otp_boot_args(root, None, &[], &[], args(&["-noshell", "-s", "m"])),
            args(&["-root", "/__beamrt__", "-bindir", "/__beamrt__/bin", "-noshell", "-s", "m"])
        );
        assert_eq!(
            otp_boot_args(root, Some(Path::new("/otp/erts-17/bin")), &[], &[], Vec::new()),
            args(&["-root", "/__beamrt__", "-bindir", "/otp/erts-17/bin"])
        );
        let given = args(&["--", "-root", "/r", "-bindir", "/b", "-boot", "/r/x"]);
        assert_eq!(otp_boot_args(root, None, &[], &[], given.clone()), given);
        assert_eq!(
            otp_boot_args(root, None, &[], &[], args(&["-bindir", "/b"])),
            args(&["-root", "/__beamrt__", "-bindir", "/b"])
        );
        // What follows `-extra` is the program's: its `-root` is not init's.
        assert_eq!(
            otp_boot_args(root, None, &[], &[], args(&["-noshell", "-extra", "-root", "/mine", "-bindir"])),
            args(&[
                "-root", "/__beamrt__", "-bindir", "/__beamrt__/bin",
                "-noshell", "-extra", "-root", "/mine", "-bindir"
            ])
        );
    }

    #[test]
    fn the_executables_own_applications_come_last_on_the_code_path() {
        let root = Path::new("/otp");
        let dirs = ["/__beamrt__/lib/a/ebin".to_owned(), "/__beamrt__/lib/b-1/ebin".to_owned()];
        assert_eq!(
            otp_boot_args(root, None, &dirs, &["-noshell"], args(&["serve"])),
            args(&[
                "-root", "/otp", "-bindir", "/otp/bin",
                "-pz", "/__beamrt__/lib/a/ebin", "/__beamrt__/lib/b-1/ebin",
                "-noshell", "--", "serve"
            ])
        );
        // Also when the command line gives the root itself.
        assert_eq!(
            otp_boot_args(root, None, &dirs[..1], &[], args(&["-root", "/r", "-bindir", "/b"])),
            args(&["-pz", "/__beamrt__/lib/a/ebin", "-root", "/r", "-bindir", "/b"])
        );
    }

    #[test]
    fn a_command_line_that_begins_with_a_plain_argument_is_kept_plain() {
        let root = Path::new("/__beamrt__");
        // Without `--`, `version` would be a second value of `-bindir`.
        assert_eq!(
            otp_boot_args(root, None, &[], &[], args(&["version", "-v"])),
            args(&["-root", "/__beamrt__", "-bindir", "/__beamrt__/bin", "--", "version", "-v"])
        );
        // The executable's own arguments come before the command line's.
        assert_eq!(
            otp_boot_args(root, None, &[], &["-noshell", "-mode", "embedded"], args(&["serve"])),
            args(&[
                "-root", "/__beamrt__", "-bindir", "/__beamrt__/bin",
                "-noshell", "-mode", "embedded", "--", "serve"
            ])
        );
        assert_eq!(
            otp_boot_args(root, None, &[], &["-noshell"], args(&["-s", "m"])),
            args(&["-root", "/__beamrt__", "-bindir", "/__beamrt__/bin", "-noshell", "-s", "m"])
        );
        assert_eq!(
            otp_boot_args(root, None, &[], &["-noshell"], Vec::new()),
            args(&["-root", "/__beamrt__", "-bindir", "/__beamrt__/bin", "-noshell"])
        );
        // After a built-in `-extra` the command line is plain as it is: no `--` among it.
        assert_eq!(
            otp_boot_args(root, None, &[], &["-noshell", "-extra", "serve"], args(&["version", "-root", "/x"])),
            args(&[
                "-root", "/__beamrt__", "-bindir", "/__beamrt__/bin",
                "-noshell", "-extra", "serve", "version", "-root", "/x"
            ])
        );
        // Built-in arguments that begin with a plain one are not a value of `-bindir`.
        assert_eq!(
            otp_boot_args(root, None, &[], &["first", "-noshell"], args(&["second"])),
            args(&[
                "-root", "/__beamrt__", "-bindir", "/__beamrt__/bin",
                "--", "first", "-noshell", "--", "second"
            ])
        );
        // A built-in `-root` or `-bindir` is the one given; after `-extra` it is not one.
        assert_eq!(
            otp_boot_args(root, None, &[], &["-root", "/r", "-noshell"], args(&["-bindir", "/b"])),
            args(&["-root", "/r", "-noshell", "-bindir", "/b"])
        );
        assert_eq!(
            otp_boot_args(root, None, &[], &["-extra", "-root", "/mine"], Vec::new()),
            args(&["-root", "/__beamrt__", "-bindir", "/__beamrt__/bin", "-extra", "-root", "/mine"])
        );
        // Nothing is put in front: the command line is init's as it is.
        let given = args(&["-root", "/r", "-bindir", "/b"]);
        assert_eq!(otp_boot_args(root, None, &[], &[], given.clone()), given);
        let plain_first = args(&["x", "-root", "/r", "-bindir", "/b"]);
        assert_eq!(otp_boot_args(root, None, &[], &[], plain_first.clone()), plain_first);
    }
}

fn init_flag_values(p: &mut Process, values: &[String]) -> Eterm {
    let values: Vec<_> = values.iter().map(|s| heap::make_charlist(p, s)).collect();
    heap::make_list(p, &values)
}

/// The executable's system flags. Its user arguments remain plain arguments.
pub fn init_get_arguments(p: &mut Process, _: &[Eterm]) -> BifResult {
    let mut terms = Vec::new();
    for (name, values) in init_flags() {
        let values = init_flag_values(p, &values);
        terms.push(heap::make_tuple(p, &[a(name), values]));
    }
    Ok(heap::make_list(p, &terms))
}

pub fn init_get_argument(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_atom() {
        return Err(Exc::badarg());
    }
    let name = atom::name(x[0].atom_id());
    for (flag, values) in init_flags() {
        if name == Some(flag) {
            let values = init_flag_values(p, &values);
            let occurrences = heap::make_list(p, &[values]);
            return Ok(heap::make_tuple(p, &[Eterm::OK, occurrences]));
        }
    }
    Ok(Eterm::ERROR)
}

/// What is left to look at of an iterator that has been used.
enum Left {
    /// `{K, V, Iter}`, of which there may be any number, and what they end in.
    Links(Eterm),
    /// The keys an ordered iterator goes on with, any number too.
    Keys { keys: Eterm, map: Eterm },
}

/// `erts_internal:mc_iterator/1` (map comprehensions, OTP 26+): a fresh iterator of a map,
/// or a validated iterator; `[]` for anything else.
///
/// Of an ordered iterator that has been used all keys that are left have to be in the map. OTP 29.1.2 looks at the
/// first `max(1, Reductions div 32)` of them (`erts_internal_map_next_3`): there the answer for one iterator is
/// another at another time, when the missing key is not the first.
pub fn mc_iterator(p: &mut Process, x: &[Eterm]) -> BifResult {
    let t = x[0];
    if t.is_map() {
        return crate::bif_ext::erts_internal_map_next(p, &[Eterm::small(0), t, a("iterator")]);
    }
    if t.is_cons() {
        // (A call that goes on is not one that failed.)
        return crate::bif_ext::erts_internal_map_next(p, &[t.head(), t.tail(), a("iterator")])
            .or_else(|e| if e.is_trap() { Err(e) } else { Ok(Eterm::NIL) });
    }
    let mut left = crate::bif::take_trap::<Left>(p, BIF_MAP_LINKS).map_or(Left::Links(t), |left| *left);
    let mut links = 0;
    let valid = loop {
        let turn_is_over = match left {
            Left::Links(it) if it.is_tuple() && it.tuple_elems().len() == 3 => {
                left = Left::Links(it.tuple_elems()[2]);
                crate::bif::budget_chunk(p, &mut links)
            }
            Left::Links(it) if it.is_cons() && it.tail().is_map() && (it.head().is_cons() || it.head().is_nil()) => {
                left = Left::Keys { keys: it.head(), map: it.tail() };
                false
            }
            Left::Links(it) => break it == a("none") || it.is_cons() && crate::bif_ext::is_map_position(it.head(), it.tail()),
            Left::Keys { keys, map } if keys.is_cons() => {
                match crate::map::find(p, map, keys.head()) {
                    Ok(Some(_)) => crate::bif::charge(p, 1),
                    Ok(None) => break false,
                    Err(_) => return Err(crate::bif::set_trap(p, BIF_MAP_LINKS, left)),
                }
                left = Left::Keys { keys: keys.tail(), map };
                p.ctx.reds_left <= 0
            }
            Left::Keys { keys, .. } => break keys.is_nil(),
        };
        if turn_is_over {
            return Err(crate::bif::set_trap(p, BIF_MAP_LINKS, left));
        }
    };
    Ok(if valid { t } else { Eterm::NIL })
}

/// `erts_internal:mc_refill/1`.
pub fn mc_refill(p: &mut Process, x: &[Eterm]) -> BifResult {
    let t = x[0];
    if !t.is_cons() {
        return Err(Exc::badarg());
    }
    crate::bif_ext::erts_internal_map_next(p, &[t.head(), t.tail(), a("iterator")])
}

/// `erlang:statistics/1` (the items libraries and benchmarks read).
pub fn statistics(p: &mut Process, x: &[Eterm]) -> BifResult {
    let rt = scheduler::runtime();
    let ms = rt.start.elapsed().as_millis() as i64;
    let item = atom::name(x[0].atom_id()).filter(|_| x[0].is_atom());
    let two = |p: &mut Process, a1: i64, a2: i64| {
        let (x1, x2) = (heap::make_int(p, a1), heap::make_int(p, a2));
        heap::make_tuple(p, &[x1, x2])
    };
    Ok(match item {
        Some("wall_clock") => two(p, ms, 0),
        Some("scheduler_wall_time") => crate::scheduler_diag::statistics(p, false),
        Some("scheduler_wall_time_all") => crate::scheduler_diag::statistics(p, true),
        Some("runtime") => {
            let cpu = crate::sys::clock::process_cpu_ms();
            two(p, cpu, 0)
        }
        Some("reductions" | "exact_reductions") => two(p, p.reductions as i64, 0),
        Some("context_switches") => two(p, scheduler::total_context_switches() as i64, 0),
        Some("garbage_collection") => {
            // `{NumberOfGCs, WordsReclaimed, 0}` over all processes, as in ERTS.
            use crate::gc::{GC_MAJOR, GC_MINOR, GC_WORDS_RECLAIMED};
            use std::sync::atomic::Ordering::Relaxed;
            let gcs = GC_MINOR.load(Relaxed) + GC_MAJOR.load(Relaxed);
            let reclaimed = GC_WORDS_RECLAIMED.load(Relaxed);
            let gcs = heap::make_int(p, gcs as i64);
            let reclaimed = heap::make_int(p, reclaimed as i64);
            heap::make_tuple(p, &[gcs, reclaimed, Eterm::small(0)])
        }
        Some("io") => {
            let z = Eterm::small(0);
            let i = heap::make_tuple(p, &[a("input"), z]);
            let o = heap::make_tuple(p, &[a("output"), z]);
            heap::make_tuple(p, &[i, o])
        }
        Some("run_queue" | "total_run_queue_lengths" | "total_active_tasks") => Eterm::small(0),
        Some("run_queue_lengths" | "active_tasks") => {
            let zs = vec![Eterm::small(0); rt.schedulers.len()];
            heap::make_list(p, &zs)
        }
        _ => return Err(Exc::badarg()),
    })
}

pub(crate) static BACKTRACE_DEPTH: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(8);

/// `erlang:system_flag(backtrace_depth, _)`: frames kept in an exception's stacktrace.
pub(crate) fn backtrace_depth() -> usize {
    BACKTRACE_DEPTH
        .load(std::sync::atomic::Ordering::Relaxed)
        .max(0) as usize
}

/// `erlang:system_flag/2` (the flags libraries set at startup); returns the old value.
pub fn system_flag(p: &mut Process, x: &[Eterm]) -> BifResult {
    use std::sync::atomic::Ordering;
    let v = x[1].as_small();
    match atom::name(x[0].atom_id()).filter(|_| x[0].is_atom()) {
        Some("scheduler_wall_time") if x[1].is_boolean() => {
            crate::scheduler_diag::set_wall_time(p, &x[1..])
        }
        Some("backtrace_depth") => {
            let n = v.filter(|n| *n >= 0).ok_or_else(Exc::badarg)?;
            Ok(Eterm::small(
                BACKTRACE_DEPTH.swap(n.min(10_000), Ordering::Relaxed),
            ))
        }
        Some("max_heap_size") => crate::max_heap::system_flag(p, x[1]),
        Some("schedulers_online") => {
            let n = scheduler::runtime().schedulers.len() as i64;
            if v != Some(n) {
                return Err(Exc::badarg());
            }
            Ok(Eterm::small(n))
        }
        _ => Err(Exc::badarg()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksums_match_zlib() {
        assert_eq!(crc32_update(0, b"abc"), 891_568_578);
        assert_eq!(crc32_update(crc32_update(0, b"ab"), b"c"), 891_568_578);
        assert_eq!(crc32_update(0, b""), 0);
        assert_eq!(crc32_update(0, b"x"), 2_363_233_923);
        assert_eq!(
            crc32_update(0, b"The quick brown fox jumps over the lazy dog"),
            0x414F_A339
        );
        assert_eq!(adler32_update(1, b"abc"), 38_600_999);
        assert_eq!(adler32_update(adler32_update(1, b"ab"), b"c"), 38_600_999);
        assert_eq!(adler32_update(1, b""), 1);
        assert_eq!(adler32_update(u32::MAX, b""), u32::MAX);
        assert_eq!(adler32_update(u32::MAX, b"x"), 0x0094_0086);
        assert_eq!(adler32_update(1, b"Wikipedia"), 0x11E6_0398);
        let big = vec![0xffu8; 100_000];
        // Reference: zlib adler32 of 100 000 bytes 0xff.
        let (mut s1, mut s2) = (1u64, 0u64);
        for &b in &big {
            s1 = (s1 + b as u64) % 65_521;
            s2 = (s2 + s1) % 65_521;
        }
        assert_eq!(adler32_update(1, &big), (s2 << 16 | s1) as u32);
    }

    #[test]
    fn civil_calendar_round_trips() {
        assert_eq!(civil_from_days(0), (1970, 1, 1));
        assert_eq!(utc_datetime(951_782_400), [2000, 2, 29, 0, 0, 0]);
        assert_eq!(utc_datetime(-1), [1969, 12, 31, 23, 59, 59]);
        for days in [-800_000i64, -1, 0, 11_016, 20_000, 2_932_896] {
            let (y, m, d) = civil_from_days(days);
            assert_eq!(days_from_civil(y, m, d), days);
        }
    }

    #[test]
    fn time_unit_conversion_floors() {
        let c = |t: i64, f: i64, to: i64| {
            convert(&Int::from_i64(t), &Int::from_i64(f), &Int::from_i64(to))
                .ok()
                .and_then(|v| v.to_i64())
                .unwrap()
        };
        // erl: convert_time_unit(1500, millisecond, second) = 1; -1500 -> -2; ...
        assert_eq!(c(1500, 1000, 1), 1);
        assert_eq!(c(-1500, 1000, 1), -2);
        assert_eq!(c(-1, 1, 1000), -1000);
        assert_eq!(c(-1, 1000, 1), -1);
        assert_eq!(c(7, 3, 2), 4);
        assert_eq!(c(-7, 3, 2), -5);
        assert_eq!(c(1, 1_000_000_000, 1_000_000), 0);
    }

    /// In however many turns the time is counted in a wide unit, it is that of the first.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn a_clock_is_read_once() {
        let run = |h: &mut crate::process::Proc| {
            let unit = heap::make_bignum(h.process(), false, &[u64::MAX; 5000]);
            let unit = h.push_root(unit);
            let in_unit = |h: &mut crate::process::Proc, ns: i128| {
                let (mut reads, mut turns) = (0, 0);
                let late = loop {
                    h.process().ctx.reds_left = 1;
                    turns += 1;
                    let read = || {
                        reads += 1;
                        ns
                    };
                    let unit = h.root(unit);
                    match native_time_in(h.process(), read, Some(unit)) {
                        Err(e) if e.is_trap() => h.yield_now(),
                        answer => break answer.unwrap(),
                    }
                };
                assert!(turns > 2 && reads == 1, "{turns} turns, {reads} readings");
                Int::from_term(late).unwrap()
            };
            // What a clock says need not fit a machine word, before 1970 or after.
            let least = [i128::from(i64::MIN), i128::from(i64::MAX)];
            let host = [i128::from(i64::MIN) * 1_000_000, i128::from(i64::MAX) * 1_000_000, 9_223_372_036_855_000_000];
            let near = [1_234_567_890_123_456_789, -1, 0, least[0], least[0] - 1, least[1], least[1] + 1];
            for ns in near.into_iter().chain(host).chain([-host[2]]) {
                let p = h.process();
                let time = Int::from_u128(ns.unsigned_abs(), ns < 0);
                let ticks = Int::from_i64(NATIVE_TIME_TICKS);
                let mut short = |unit| Int::from_term(native_time_in(p, || ns, unit).unwrap()).unwrap();
                for unit in [None, Some(crate::atom!("native")), Some(crate::atom!("nanosecond")), Some(Eterm::small(NATIVE_TIME_TICKS))] {
                    assert_eq!(short(unit), time);
                }
                let seconds = ns.div_euclid(1_000_000_000);
                assert_eq!(short(Some(crate::atom!("second"))), Int::from_u128(seconds.unsigned_abs(), seconds < 0));
                for to in [1, 3, 1000, 1 << 40, crate::term::MAX_SMALL] {
                    assert_eq!(short(Some(Eterm::small(to))), convert(&time, &ticks, &Int::from_i64(to)).unwrap(), "{ns} in {to}");
                }
                let wide = Int::from_term(h.root(unit)).unwrap();
                assert_eq!(in_unit(h, ns), convert(&time, &ticks, &wide).unwrap(), "{ns}");
                h.gc_if_needed();
            }
            // What is no unit is refused without a reading.
            let p = h.process();
            let wrong = [Eterm::small(0), heap::make_bignum(p, true, &[1, 1]), Eterm::NIL, crate::atom!("no_unit")];
            assert!(wrong.iter().all(|&unit| native_time_in(p, || unreachable!(), Some(unit)) == Err(Exc::badarg())));
        };
        assert_eq!(scheduler::spawn_and_wait(run, Default::default()).term, Eterm::NORMAL);
    }

    /// Every byte is looked at, in turns, wherever the binary begins.
    #[test]
    fn a_long_binary_is_looked_at_in_turns() {
        let guard = scheduler::TestProcGuard::register(990_907);
        let p = unsafe { guard.cell.proc_mut() };
        for size in [0usize, 1, 255, 1023, 1024, 1025, 100_000] {
            for wide in [None, Some(0), Some(size / 2), size.checked_sub(1)] {
                if wide.is_some_and(|at| at >= size) {
                    continue;
                }
                let mut bytes = vec![b'a'; size];
                if let Some(at) = wide {
                    bytes[at] = 0x80;
                }
                // The same, four bits further on.
                let mut shifted = vec![0; size + 1];
                for (i, byte) in bytes.iter().enumerate() {
                    shifted[i] |= byte >> 4;
                    shifted[i + 1] |= byte << 4;
                }
                let shifted = heap::make_binary(p, &shifted);
                for binary in [heap::make_binary(p, &bytes), heap::make_sub_binary(p, shifted, 4, 8 * size as u64)] {
                    let mut turns = 0;
                    let answer = loop {
                        turns += 1;
                        p.ctx.reds_left = 1;
                        match bin_is_7bit(p, &[binary]) {
                            Err(e) if e.is_trap() => {}
                            answer => break answer,
                        }
                    };
                    assert_eq!(answer, Ok(Eterm::from_bool(wide.is_none())), "{size} {wide:?}");
                    assert_eq!(turns, wide.map_or(size.max(1), |at| at + 1).div_ceil(1024), "{size} {wide:?}");
                }
            }
        }
    }

    /// A long conversion takes turns, and comes to the same as at once.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn a_long_conversion_takes_turns() {
        let mut n = 1u64;
        let mut number = |limbs: usize, neg: bool| {
            let mag = (0..limbs).map(|_| { n = n.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(11).rotate_left(23); n | 1 });
            Int { neg, mag: mag.collect() }
        };
        // (Each at once first, here: that takes seconds, which a process may not have a scheduler for.)
        let sizes = [(300, 200, 100), (3000, 1, 5), (1, 900, 700), (2, 9000, 1), (400, 400, 1), (65_000, 1, 535), (65_000, 1, 536)];
        let cases: Vec<_> = sizes.into_iter().flat_map(|size| [(false, size), (true, size)]).map(|(neg, (t, from, to))| {
            let (t, from, to) = (number(t, neg), number(from, false), number(to, false));
            let once = convert(&t, &from, &to).ok().filter(|r| crate::bignum::fits(&r.mag));
            (t, from, to, once)
        }).collect();
        let run = |h: &mut crate::process::Proc| {
            for (i, (t, from, to, once)) in cases.into_iter().enumerate() {
                assert!(Conversion::long(&t, &from, &to), "{i}");
                let work = t.mag.len() * from.mag.len() + (t.mag.len() + from.mag.len()) * to.mag.len();
                let (mut slices, mut job) = (0, Conversion::new(t, from, to));
                let answer = loop {
                    slices += 1;
                    h.process().ctx.reds_left = 5;
                    match job.resume(h.process()) {
                        Err(e) => assert!(e.is_trap()),
                        Ok(answer) => break answer,
                    }
                    job = *crate::bif::take_trap(h.process(), crate::bif::BIF_CONVERT_TIME_UNIT).unwrap();
                    h.yield_now();
                };
                assert!(slices > 1 || work < 50_000, "{i}");
                assert_eq!(answer.map(|t| Int::from_term(t).unwrap()), once, "{i}");
                h.gc_if_needed();
            }
        };
        assert_eq!(scheduler::spawn_and_wait(run, Default::default()).term, Eterm::NORMAL);
    }
}
