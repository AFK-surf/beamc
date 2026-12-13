//! Resumable integer operations. Each transition touches a bounded number of
//! limbs. The process keeps operand storage live and fixed across a trap.

use super::IntRef;
use crate::bif::{budget_chunk, set_trap, take_trap, BifResult, Exc};
use crate::heap::{self, BignumBuilder};
use crate::process::Process;
use crate::term::Eterm;

use crate::bif::{BIF_BIGNUM_ARITHMETIC as ARITHMETIC_TRAP, BIF_BIGNUM_PARSE, BIF_BIGNUM_TO_LIST};

// Reuse the contiguous kernels for bounded operations, especially multiplication
// by one limb and division producing one quotient limb. Bound both operand scans
// and the number of schoolbook operations before calling the synchronous kernel.
const DIRECT_LIMBS: usize = 4096;
const DIRECT_LIMB_WORK: usize = 16_384;

fn bounded_kernel(p: &mut Process, limbs: usize, work: usize) -> bool {
    if limbs > DIRECT_LIMBS || work > DIRECT_LIMB_WORK {
        return false;
    }
    crate::bif::charge(p, (work / 64) as i64);
    true
}

#[derive(Clone, Copy)]
pub(crate) enum Operation {
    Mul,
    Div,
    Rem,
    ShiftLeft,
    ShiftRight,
}

pub(crate) fn arithmetic(p: &mut Process, x: Eterm, y: Eterm, op: Operation) -> BifResult {
    let mut job = if let Some(job) = take_trap::<ArithJob>(p, ARITHMETIC_TRAP) {
        *job
    } else {
        match op {
            Operation::Mul if x.is_float() || y.is_float() => return crate::bif::mul(p, x, y),
            _ => {}
        }
        let xref = IntRef::of(x).ok_or_else(Exc::badarith)?;
        let yref = IntRef::of(y).ok_or_else(Exc::badarith)?;
        let (a, b) = (xref.mag(), yref.mag());
        let (calc, negative) = match op {
            Operation::Mul => {
                if a.is_empty() || b.is_empty() {
                    return Ok(Eterm::small(0));
                }
                if super::product_exceeds_limit(a.len(), b.len()) {
                    return Err(Exc::system_limit());
                }
                if bounded_kernel(p, a.len().max(b.len()), a.len().saturating_mul(b.len())) {
                    return crate::bif::mul(p, x, y);
                }
                (Calc::Multiply(Multiply::default()), xref.neg != yref.neg)
            }
            Operation::Div | Operation::Rem => {
                if b.is_empty() {
                    return Err(Exc::badarith());
                }
                let rem = matches!(op, Operation::Rem);
                if a.len() < b.len() {
                    return Ok(if rem { x } else { Eterm::small(0) });
                }
                let quotient_limbs = a.len() - b.len() + 1;
                let work = a
                    .len()
                    .saturating_add(b.len().saturating_mul(quotient_limbs));
                if bounded_kernel(p, a.len(), work) {
                    return if rem {
                        crate::bif::rem(p, x, y)
                    } else {
                        crate::bif::int_div(p, x, y)
                    };
                }
                (
                    Calc::Divide(Box::new(Divide::new(a, b, rem))),
                    if rem { xref.neg } else { xref.neg != yref.neg },
                )
            }
            Operation::ShiftLeft | Operation::ShiftRight => {
                let left = matches!(op, Operation::ShiftLeft);
                let Some(amount) = y.as_small() else {
                    return if left != yref.neg && !a.is_empty() {
                        Err(Exc::system_limit())
                    } else {
                        Ok(Eterm::small(if left == yref.neg && xref.neg {
                            -1
                        } else {
                            0
                        }))
                    };
                };
                let shift = if left { amount } else { -amount };
                if a.is_empty() || shift == 0 {
                    return Ok(x);
                }
                if shift > 0 && super::shift_exceeds_limit(a.len(), shift as u64) {
                    return Err(Exc::system_limit());
                }
                if a.len() <= 8 && shift <= 512 {
                    return if left {
                        crate::bif::bsl(p, x, y)
                    } else {
                        crate::bif::bsr(p, x, y)
                    };
                }
                let words = shift.unsigned_abs() / 64;
                if shift < 0 && words >= a.len() as u64 {
                    return Ok(Eterm::small(if xref.neg { -1 } else { 0 }));
                }
                (
                    Calc::Shift(Shift {
                        left: shift >= 0,
                        words: words as usize,
                        bits: (shift.unsigned_abs() % 64) as u32,
                        lost: false,
                        carry: false,
                        index: 0,
                        round: 0,
                    }),
                    xref.neg,
                )
            }
        };
        ArithJob {
            x: xref,
            y: yref,
            calc,
            output: Magnitude::new(negative),
        }
    };
    let mut steps = 0;
    loop {
        let done = match &mut job.calc {
            Calc::Multiply(mul) => mul.step(job.x.mag(), job.y.mag(), &mut job.output.limbs),
            Calc::Divide(div) => div.step(job.x.mag(), job.y.mag(), &mut job.output.limbs),
            Calc::Shift(shift) => shift.step(job.x.mag(), job.x.neg, &mut job.output.limbs),
            Calc::Result => {
                if let Some(result) = job.output.step(p) {
                    return result;
                }
                false
            }
        };
        if done {
            job.calc = Calc::Result;
        }
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, ARITHMETIC_TRAP, job));
        }
    }
}

struct ArithJob {
    x: IntRef,
    y: IntRef,
    calc: Calc,
    output: Magnitude,
}

enum Calc {
    Multiply(Multiply),
    Divide(Box<Divide>),
    Shift(Shift),
    Result,
}

struct Magnitude {
    negative: bool,
    limbs: Vec<u64>,
    builder: Option<BignumBuilder>,
}

impl Magnitude {
    fn new(negative: bool) -> Self {
        Self {
            negative,
            limbs: Vec::new(),
            builder: None,
        }
    }

    /// One bounded step of building the result; `system_limit` once the trimmed result
    /// has more than `BIG_ARITY_MAX` limbs.
    fn step(&mut self, p: &mut Process) -> Option<BifResult> {
        if let Some(builder) = &mut self.builder {
            if builder.extend(&self.limbs) {
                return self.builder.take().map(|b| Ok(b.finish()));
            }
        } else if self.limbs.last() == Some(&0) {
            self.limbs.pop();
        } else if self.limbs.len() > super::BIG_ARITY_MAX {
            return Some(Err(Exc::system_limit()));
        } else if self.limbs.len() <= 1 {
            return Some(Ok(heap::make_bignum(p, self.negative, &self.limbs)));
        } else {
            self.builder = Some(BignumBuilder::new(p, self.negative, self.limbs.len()));
        }
        None
    }
}

#[derive(Default)]
struct Multiply {
    row: usize,
    col: usize,
    carry: u128,
}

impl Multiply {
    fn step(&mut self, a: &[u64], b: &[u64], out: &mut Vec<u64>) -> bool {
        if self.row == a.len() {
            return true;
        }
        let index = self.row + self.col;
        if index == out.len() {
            out.push(0);
        }
        let x = a[self.row];
        if x == 0 {
            // Advance just one row per budgeted step. Keep any earlier contribution
            // at this index, or the zero just appended for a gap between rows.
            self.row += 1;
        } else if self.col == b.len() {
            out[index] = self.carry as u64;
            self.row += 1;
            self.col = 0;
            self.carry = 0;
        } else {
            let product = u128::from(x) * u128::from(b[self.col])
                + u128::from(out[index])
                + self.carry;
            out[index] = product as u64;
            self.carry = product >> 64;
            self.col += 1;
        }
        false
    }
}

enum DivPhase {
    Prepare,
    Estimate,
    Subtract,
    Correct,
    Unnormalize,
    Done,
}

struct Divide {
    u: Vec<u64>,
    v: Vec<u64>,
    q: Vec<u64>,
    shift: u32,
    digit: usize,
    index: usize,
    carry: u128,
    borrow: i128,
    quotient: u128,
    want_remainder: bool,
    phase: DivPhase,
}

fn normalized(src: &[u64], index: usize, bits: u32) -> u64 {
    let low = src.get(index).copied().unwrap_or(0) << bits;
    let high = if index != 0 && bits != 0 {
        src[index - 1] >> (64 - bits)
    } else {
        0
    };
    low | high
}

impl Divide {
    fn new(a: &[u64], b: &[u64], want_remainder: bool) -> Self {
        Self {
            u: Vec::new(),
            v: Vec::new(),
            q: Vec::new(),
            shift: b.last().expect("nonzero integer").leading_zeros(),
            digit: a.len() - b.len(),
            index: 0,
            carry: 0,
            borrow: 0,
            quotient: 0,
            want_remainder,
            phase: DivPhase::Prepare,
        }
    }

    // Knuth division, using the same normalized limbs and digit correction
    // as the short synchronous path.
    fn step(&mut self, a: &[u64], b: &[u64], result: &mut Vec<u64>) -> bool {
        if b.len() == 1 {
            if self.index == a.len() {
                if self.want_remainder {
                    result.push(self.carry as u64);
                    return true;
                }
                if let Some(limb) = self.q.pop() {
                    result.push(limb);
                    return false;
                }
                return true;
            }
            let cur = self.carry << 64 | u128::from(a[a.len() - 1 - self.index]);
            let divisor = u128::from(b[0]);
            self.carry = cur % divisor;
            if !self.want_remainder {
                self.q.push((cur / divisor) as u64);
            }
            self.index += 1;
            return false;
        }
        let n = b.len();
        let j = self.digit;
        match self.phase {
            DivPhase::Prepare => {
                if self.u.len() <= a.len() {
                    self.u.push(normalized(a, self.u.len(), self.shift));
                }
                if self.v.len() < n {
                    self.v.push(normalized(b, self.v.len(), self.shift));
                }
                if self.u.len() > a.len() {
                    self.phase = DivPhase::Estimate;
                }
            }
            DivPhase::Estimate => {
                self.quotient = super::estimate_digit(&self.u, &self.v, j);
                self.index = 0;
                self.carry = 0;
                self.borrow = 0;
                self.phase = DivPhase::Subtract;
            }
            DivPhase::Subtract => {
                let index = self.index;
                if index < n {
                    let prod = self.quotient * u128::from(self.v[index]) + self.carry;
                    self.carry = prod >> 64;
                    let value =
                        i128::from(self.u[j + index]) - self.borrow - i128::from(prod as u64);
                    self.u[j + index] = value as u64;
                    self.borrow = i128::from(value < 0);
                    self.index += 1;
                } else {
                    let value = i128::from(self.u[j + n]) - self.borrow - self.carry as i128;
                    self.u[j + n] = value as u64;
                    if value < 0 {
                        self.quotient -= 1;
                        self.carry = 0;
                        self.index = 0;
                        self.phase = DivPhase::Correct;
                    } else {
                        self.next_digit();
                    }
                }
            }
            DivPhase::Correct => {
                let index = self.index;
                if index < n {
                    let value =
                        u128::from(self.u[j + index]) + u128::from(self.v[index]) + self.carry;
                    self.u[j + index] = value as u64;
                    self.carry = value >> 64;
                    self.index += 1;
                } else {
                    self.u[j + n] = self.u[j + n].wrapping_add(self.carry as u64);
                    self.next_digit();
                }
            }
            DivPhase::Unnormalize => {
                if self.index < n {
                    let i = self.index;
                    result.push(if self.shift == 0 {
                        self.u[i]
                    } else {
                        self.u[i] >> self.shift | self.u[i + 1] << (64 - self.shift)
                    });
                    self.index += 1;
                } else {
                    self.phase = DivPhase::Done;
                }
            }
            DivPhase::Done => {
                if let Some(limb) = self.q.pop() {
                    result.push(limb);
                } else {
                    return true;
                }
            }
        }
        false
    }

    fn next_digit(&mut self) {
        if !self.want_remainder {
            self.q.push(self.quotient as u64);
        }
        if self.digit > 0 {
            self.digit -= 1;
            self.phase = DivPhase::Estimate;
        } else if self.want_remainder {
            self.index = 0;
            self.phase = DivPhase::Unnormalize;
        } else {
            self.phase = DivPhase::Done;
        }
    }
}

struct Shift {
    left: bool,
    words: usize,
    bits: u32,
    lost: bool,
    carry: bool,
    index: usize,
    round: usize,
}

impl Shift {
    fn step(&mut self, a: &[u64], negative: bool, out: &mut Vec<u64>) -> bool {
        if self.left {
            if out.len() < self.words {
                out.push(0);
            } else if self.index <= a.len() {
                out.push(normalized(a, self.index, self.bits));
                self.index += 1;
            } else {
                return true;
            }
        } else if self.index < self.words {
            self.lost |= a[self.index] != 0;
            self.index += 1;
        } else if self.index < a.len() {
            let low = a[self.index];
            if self.index == self.words && self.bits != 0 {
                self.lost |= low & ((1 << self.bits) - 1) != 0;
            }
            let high = if self.bits == 0 {
                0
            } else {
                a.get(self.index + 1).copied().unwrap_or(0) << (64 - self.bits)
            };
            out.push(low >> self.bits | high);
            self.index += 1;
        } else if negative && (self.lost || self.carry) {
            self.lost = false;
            if let Some(limb) = out.get_mut(self.round) {
                (*limb, self.carry) = limb.overflowing_add(1);
                self.round += 1;
            } else {
                out.push(1);
                self.carry = false;
            }
        } else {
            return true;
        }
        false
    }
}

struct ToList {
    input: IntRef,
    mag: Vec<u64>,
    prepared: bool,
    radix: u64,
    divisor: u64,
    width: usize,
    index: usize,
    rest: u128,
    list: Eterm,
}

const DIGITS: &[u8] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

pub(crate) fn to_list(p: &mut Process, term: Eterm, radix: u32) -> BifResult {
    let mut state = if let Some(state) = take_trap::<ToList>(p, BIF_BIGNUM_TO_LIST) {
        *state
    } else {
        let input = IntRef::of(term).ok_or_else(Exc::badarg)?;
        let radix = u64::from(radix);
        let (divisor, width) = super::radix_chunk(radix);
        ToList {
            input,
            mag: Vec::new(),
            prepared: false,
            radix,
            divisor,
            width,
            index: 0,
            rest: 0,
            list: Eterm::NIL,
        }
    };
    let mut work = 0;
    loop {
        if !state.prepared {
            if let Some(&limb) = state.input.mag().get(state.mag.len()) {
                state.mag.push(limb);
            } else {
                state.prepared = true;
                state.index = state.mag.len();
            }
        } else if state.index > 0 {
            state.index -= 1;
            let value = state.rest << 64 | u128::from(state.mag[state.index]);
            let divisor = u128::from(state.divisor);
            state.mag[state.index] = (value / divisor) as u64;
            state.rest = value % divisor;
            if state.mag.last() == Some(&0) {
                state.mag.pop();
            }
        } else if state.rest != 0 || !state.mag.is_empty() {
            let mut digits = state.rest as u64;
            for _ in 0..state.width {
                let digit = Eterm::small(i64::from(DIGITS[(digits % state.radix) as usize]));
                state.list = heap::make_cons(p, digit, state.list);
                digits /= state.radix;
                if digits == 0 && state.mag.is_empty() {
                    break;
                }
            }
            state.index = state.mag.len();
            state.rest = 0;
        } else {
            return Ok(if state.input.neg {
                heap::make_cons(p, Eterm::small(i64::from(b'-')), state.list)
            } else {
                state.list
            });
        }
        if budget_chunk(p, &mut work) {
            return Err(set_trap(p, BIF_BIGNUM_TO_LIST, state));
        }
    }
}

struct Parse {
    /// The digits after any sign.
    digits: Eterm,
    list: Eterm,
    radix: u64,
    digit: Option<u128>,
    limb: usize,
    output: Magnitude,
    seen: bool,
    /// Elements after the leading zeros, counted while every element is checked first.
    significant: u64,
    /// Where among them the first that is not a digit of `radix` is.
    first_bad: Option<u64>,
    checked: bool,
}

/// `list_to_integer/1,2` as OTP 29 (`erlang.erl`): an element that is not a byte, or an
/// improper list, is `badarg`; so is a non-digit among the first `digits_per_small + 1`
/// after the sign and the leading zeros (OTP reads those as a small first). Past them the
/// text is parsed as `binary_to_integer/2` does (`Int::parse`): its size limits
/// (`system_limit`), then any other non-digit (`badarg`), then the integer's own limit, each
/// before computing.
pub(crate) fn parse_list(p: &mut Process, list: Eterm, radix: u32) -> BifResult {
    let mut state = if let Some(state) = take_trap::<Parse>(p, BIF_BIGNUM_PARSE) {
        *state
    } else {
        let sign = list.is_cons().then(|| list.head().as_small()).flatten();
        let negative = sign == Some(i64::from(b'-'));
        let signed = negative || sign == Some(i64::from(b'+'));
        let digits = if signed { list.tail() } else { list };
        Parse {
            digits,
            list: digits,
            radix: u64::from(radix),
            digit: None,
            limb: 0,
            output: Magnitude::new(negative),
            seen: false,
            significant: 0,
            first_bad: None,
            checked: false,
        }
    };
    let mut work = 0;
    loop {
        if !state.checked {
            if state.list.is_cons() {
                let byte = state
                    .list
                    .head()
                    .as_small()
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or_else(Exc::badarg)?;
                let digit = char::from(byte).to_digit(radix);
                state.list = state.list.tail();
                state.seen = true;
                if state.significant != 0 || digit != Some(0) {
                    if digit.is_none() && state.first_bad.is_none() {
                        state.first_bad = Some(state.significant);
                    }
                    state.significant += 1;
                }
            } else if !state.list.is_nil()
                || !state.seen
                || state
                    .first_bad
                    .is_some_and(|i| i <= super::digits_per_small(radix))
            {
                return Err(Exc::badarg());
            } else if super::text_size_exceeds(state.significant, radix) {
                return Err(Exc::system_limit());
            } else if state.first_bad.is_some() {
                return Err(Exc::badarg());
            } else if super::digits_exceed_limit(state.significant, radix) {
                return Err(Exc::system_limit());
            } else {
                state.checked = true;
                state.list = state.digits;
            }
        } else if let Some(carry) = state.digit.take() {
            if let Some(limb) = state.output.limbs.get_mut(state.limb) {
                let value = u128::from(*limb) * u128::from(state.radix) + carry;
                *limb = value as u64;
                state.digit = Some(value >> 64);
                state.limb += 1;
            } else if carry != 0 {
                state.output.limbs.push(carry as u64);
            }
        } else if state.list.is_cons() {
            let digit = state
                .list
                .head()
                .as_small()
                .and_then(|n| u8::try_from(n).ok())
                .and_then(|byte| char::from(byte).to_digit(radix))
                .ok_or_else(Exc::badarg)?;
            state.list = state.list.tail();
            state.limb = 0;
            state.digit = Some(u128::from(digit));
        } else if let Some(result) = state.output.step(p) {
            return result;
        }
        if budget_chunk(p, &mut work) {
            return Err(set_trap(p, BIF_BIGNUM_PARSE, state));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bignum::{mul_mag_into, Int, WasmMagnitude};

    // Add each two-limb partial product separately, propagating its carry immediately.
    fn reference_product(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                let mut add = u128::from(x) * u128::from(y);
                let mut k = i + j;
                while add != 0 {
                    add += u128::from(out[k]);
                    out[k] = add as u64;
                    add >>= 64;
                    k += 1;
                }
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    #[test]
    fn sparse_products_preserve_partial_sums_and_carries() {
        let m = u64::MAX;
        let cases: &[(&[u64], &[u64])] = &[
            (&[0, 0, m, 0, 0, 1], &[m, 0, m]),
            (&[m, 0, m, m], &[m, m, m]),
            (&[m, 0, 0, 0, 0, 0, 0, 1], &[m, m]),
            (&[0, 1], &[0, 1]),
        ];
        for &(left, right) in cases {
            let expected = reference_product(left, right);
            for (a, b) in [(left, right), (right, left)] {
                let mut out = vec![42; a.len() + b.len()];
                mul_mag_into(&mut out, a, b);
                assert_eq!(out, expected);
                let mut out = vec![42; a.len() + b.len()];
                WasmMagnitude::product(a, b).write_vec(&mut out);
                assert_eq!(out, expected);

                out.clear();
                let mut mul = Multiply::default();
                for (i, &x) in a.iter().enumerate() {
                    let steps = if x == 0 { 1 } else { b.len() + 1 };
                    for _ in 0..steps {
                        assert!(!mul.step(a, b, &mut out));
                    }
                    assert_eq!((mul.row, mul.col, mul.carry), (i + 1, 0, 0));
                }
                assert!(mul.step(a, b, &mut out));
                crate::bignum::trim(&mut out);
                assert_eq!(out, expected);
            }
        }
    }

    #[test]
    fn sparse_products_trap_inside_a_run_of_zero_rows() {
        use crate::bif::ELEMS_PER_RED;
        use crate::process::{Entry, MIN_HEAP_SIZE};

        let mut p = Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        // Exceed the direct kernel's work limit with a long initial gap.
        let mut a = [0; 129];
        a[128] = u64::MAX;
        let b = [u64::MAX; 129];
        let x = heap::make_bignum(&mut p, true, &a);
        let y = heap::make_bignum(&mut p, false, &b);
        p.ctx.reds_left = 1;
        assert!(arithmetic(&mut p, x, y, Operation::Mul).unwrap_err().is_trap());
        let trap = p.trap.as_ref().unwrap();
        let saved = trap.state.downcast_ref::<ArithJob>().unwrap();
        let Calc::Multiply(mul) = &saved.calc else {
            panic!("expected multiplication")
        };
        assert_eq!((mul.row, mul.col, mul.carry), (ELEMS_PER_RED, 0, 0));
        assert_eq!(saved.output.limbs, [0; ELEMS_PER_RED]);

        p.ctx.reds_left = beamc_core::abi::CONTEXT_REDS;
        let product = arithmetic(&mut p, x, y, Operation::Mul).unwrap();
        let result = Int::from_term(product).unwrap();
        assert!(result.neg);
        assert_eq!(result.mag, reference_product(&a, &b));
    }
}
