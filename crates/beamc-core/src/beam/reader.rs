//! Big-endian byte reader and BEAM compact-term operand decoder.
//!
//! Compact term encoding (`beam_asm:encode/2`, `beam_file.c`):
//! - low 3 bits = tag: `u`=0, `i`=1, `a`=2, `x`=3, `y`=4, `f`=5, `h`=6, `z`=7 (extended);
//! - bit 3 clear: 4-bit value in bits 7..4;
//! - bits 4..3 = `01`: 11-bit value (bits 7..5 high, next byte low);
//! - bits 4..3 = `11`: bits 7..5 = byte count - 2, or `111` followed by a nested `u`-tagged
//!   count + 9. Bytes are big-endian; for tag `i` they are two's complement.
//! - `z` (extended) tags, value in bits 7..4: 0 float (8 bytes), 1 list, 2 float register,
//!   3 allocation list, 4 literal, 5 type-tagged register.

use super::BeamArg;
use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

pub const TAG_U: u8 = 0;
pub const TAG_I: u8 = 1;
pub const TAG_A: u8 = 2;
pub const TAG_X: u8 = 3;
pub const TAG_Y: u8 = 4;
pub const TAG_F: u8 = 5;
pub const TAG_H: u8 = 6;
pub const TAG_Z: u8 = 7;

/// Maximum nesting of extended lists inside operands (lists never nest in OTP 29 code).
const MAX_ARG_DEPTH: u32 = 4;

pub fn rd_err(msg: &str, at: usize) -> CompileError {
    let mut s = String::from(msg);
    s.push_str(" at byte ");
    push_u64(&mut s, at as u64);
    CompileError::new("beam_decode", s)
}

pub fn push_u64(s: &mut String, v: u64) {
    let mut digits: [u8; 20] = [0; 20];
    let mut n = 0;
    let mut x = v;
    if x == 0 {
        s.push('0');
        return;
    }
    while x > 0 {
        digits[n] = (x % 10) as u8;
        x /= 10;
        n += 1;
    }
    while n > 0 {
        s.push(digit_char(digits[n - 1]));
        n -= 1;
    }
}

/// ASCII character of a decimal digit `d` (`d <= 9`); an explicit `match` instead of a
/// `u8 as char` cast keeps the function inside the Charon/Aeneas-extractable subset.
fn digit_char(d: u8) -> char {
    match d {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        _ => '9',
    }
}

pub struct Reader<'a> {
    pub data: &'a [u8],
    pub pos: usize,
}

impl<'a> Reader<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Reader { data, pos: 0 }
    }

    pub fn at_end(&self) -> bool {
        self.pos >= self.data.len()
    }

    pub fn remaining(&self) -> usize {
        self.data.len() - self.pos
    }

    pub fn u8(&mut self) -> Result<u8, CompileError> {
        if self.pos >= self.data.len() {
            return Err(rd_err("unexpected end of data", self.pos));
        }
        let b = self.data[self.pos];
        self.pos += 1;
        Ok(b)
    }

    pub fn u16(&mut self) -> Result<u32, CompileError> {
        let hi = self.u8()? as u32;
        let lo = self.u8()? as u32;
        Ok((hi << 8) | lo)
    }

    pub fn u32(&mut self) -> Result<u32, CompileError> {
        let a = self.u16()?;
        let b = self.u16()?;
        Ok((a << 16) | b)
    }

    pub fn take(&mut self, n: usize) -> Result<&'a [u8], CompileError> {
        if n > self.remaining() {
            return Err(rd_err("truncated field", self.pos));
        }
        let s = &self.data[self.pos..self.pos + n];
        self.pos += n;
        Ok(s)
    }
}

/// Raw decoded integer payload of a non-extended compact term.
pub enum RawVal {
    /// Value fits in 64 bits (unsigned interpretation for non-`i` tags).
    Small(u64),
    /// Signed value (tag `i`) that fits in `i64`.
    Signed(i64),
    /// Wide integer as minimal big-endian two's-complement bytes.
    Big(Vec<u8>),
}

fn wide_integer(bytes: &[u8], first: usize, unsigned: bool) -> RawVal {
    let pad = unsigned && bytes[first] & 0x80 != 0;
    let len = bytes.len() - first;
    let mut out = Vec::with_capacity(if pad { len + 1 } else { len });
    if pad {
        out.push(0);
    }
    let mut i = first;
    while i < bytes.len() {
        out.push(bytes[i]);
        i += 1;
    }
    RawVal::Big(out)
}

/// Decode the integer payload of a compact term whose first byte `b` was already consumed.
pub fn read_int_payload(r: &mut Reader, b: u8, tag: u8) -> Result<RawVal, CompileError> {
    read_int_payload_at(r, b, tag, false)
}

/// `read_int_payload`; `nested` is set while decoding the `u`-tagged byte count of a
/// bignum, which must itself be a short (non-bignum) encoding: `beam_asm` always emits it
/// that way, and allowing a nested bignum would let a hostile chain of `0xF8` bytes recurse
/// once per input byte (stack exhaustion).
fn read_int_payload_at(
    r: &mut Reader,
    b: u8,
    tag: u8,
    nested: bool,
) -> Result<RawVal, CompileError> {
    if (b & 0x08) == 0 {
        let v = (b >> 4) as u64;
        return Ok(if tag == TAG_I {
            RawVal::Signed(v as i64)
        } else {
            RawVal::Small(v)
        });
    }
    if (b & 0x10) == 0 {
        let lo = r.u8()? as u64;
        let v = (((b & 0xE0) as u64) << 3) | lo;
        return Ok(if tag == TAG_I {
            RawVal::Signed(v as i64)
        } else {
            RawVal::Small(v)
        });
    }
    let len_code = (b >> 5) as usize;
    let len: usize = if len_code == 7 {
        let start = r.pos;
        if nested {
            return Err(rd_err("invalid bignum length", start));
        }
        let lb = r.u8()?;
        if (lb & 0x07) != TAG_U {
            return Err(rd_err("bignum length must be u-tagged", start));
        }
        let inner = read_int_payload_at(r, lb, TAG_U, true)?;
        match inner {
            RawVal::Small(n) => {
                if n > (1u64 << 24) {
                    return Err(rd_err("bignum length too large", start));
                }
                n as usize + 9
            }
            _ => return Err(rd_err("invalid bignum length", start)),
        }
    } else {
        len_code + 2
    };
    let start = r.pos;
    let bytes = r.take(len)?;
    if tag == TAG_I {
        // Strip redundant sign-extension bytes.
        let neg = (bytes[0] & 0x80) != 0;
        let mut first = 0;
        while first + 1 < bytes.len() {
            let redundant = if neg {
                bytes[first] == 0xFF && (bytes[first + 1] & 0x80) != 0
            } else {
                bytes[first] == 0x00 && (bytes[first + 1] & 0x80) == 0
            };
            if redundant {
                first += 1;
            } else {
                break;
            }
        }
        let n = bytes.len() - first;
        if n <= 8 {
            let mut v: u64 = if neg { u64::MAX } else { 0 };
            let mut i = first;
            while i < bytes.len() {
                v = (v << 8) | bytes[i] as u64;
                i += 1;
            }
            return Ok(RawVal::Signed(v as i64));
        }
        Ok(wide_integer(bytes, first, false))
    } else {
        // Untagged integers in operand lists can exceed a machine word.
        // Other tags identify bounded structural operands.
        let mut first = 0;
        while first < bytes.len() && bytes[first] == 0 {
            first += 1;
        }
        if bytes.len() - first > 8 {
            if tag == TAG_U {
                return Ok(wide_integer(bytes, first, true));
            }
            return Err(rd_err("unsigned operand exceeds 64 bits", start));
        }
        let mut v: u64 = 0;
        let mut i = first;
        while i < bytes.len() {
            v = (v << 8) | bytes[i] as u64;
            i += 1;
        }
        Ok(RawVal::Small(v))
    }
}

fn read_u_small(r: &mut Reader) -> Result<u64, CompileError> {
    let at = r.pos;
    let b = r.u8()?;
    if (b & 0x07) != TAG_U {
        return Err(rd_err("expected u-tagged operand", at));
    }
    match read_int_payload(r, b, TAG_U)? {
        RawVal::Small(v) => Ok(v),
        _ => Err(rd_err("expected small unsigned operand", at)),
    }
}

fn to_u32(v: u64, at: usize) -> Result<u32, CompileError> {
    if v > u32::MAX as u64 {
        Err(rd_err("operand exceeds 32 bits", at))
    } else {
        Ok(v as u32)
    }
}

/// One `(kind, count)` item of an extended allocation list.
fn read_alloc_item(r: &mut Reader, at: usize) -> Result<(u32, u32), CompileError> {
    let kind = read_u_small(r)?;
    let count = read_u_small(r)?;
    if kind > 2 {
        return Err(rd_err("invalid allocation list kind", at));
    }
    Ok((kind as u32, to_u32(count, at)?))
}

/// Decode one compact-term operand. Atom operands are converted to **0-based** indices into
/// `BeamModule::atoms` (BEAM atom index 0 is `[]` and becomes `BeamArg::Nil`).
pub fn read_arg(r: &mut Reader, depth: u32) -> Result<BeamArg, CompileError> {
    let at = r.pos;
    let b = r.u8()?;
    let tag = b & 0x07;
    if tag == TAG_Z {
        if (b & 0x08) != 0 {
            return Err(rd_err("invalid extended tag encoding", at));
        }
        let ext = b >> 4;
        match ext {
            0 => {
                let bytes = r.take(8)?;
                let mut v: u64 = 0;
                let mut i = 0;
                while i < 8 {
                    v = (v << 8) | bytes[i] as u64;
                    i += 1;
                }
                Ok(BeamArg::FloatBits(v))
            }
            1 => {
                if depth >= MAX_ARG_DEPTH {
                    return Err(rd_err("extended list nested too deeply", at));
                }
                let n = read_u_small(r)?;
                if n > r.remaining() as u64 {
                    return Err(rd_err("extended list length exceeds code size", at));
                }
                let mut elems = Vec::with_capacity(n as usize);
                // No `?` inside the loop (Aeneas: no early return from loops): the first
                // error is recorded and stops the loop.
                let mut err: Option<CompileError> = None;
                let mut i = 0;
                while i < n {
                    match read_arg(r, depth + 1) {
                        Ok(a) => {
                            elems.push(a);
                            i += 1;
                        }
                        Err(e) => {
                            err = Some(e);
                            i = n;
                        }
                    }
                }
                match err {
                    Some(e) => Err(e),
                    None => Ok(BeamArg::List(elems)),
                }
            }
            2 => {
                let v = read_u_small(r)?;
                Ok(BeamArg::FReg(to_u32(v, at)?))
            }
            3 => {
                let n = read_u_small(r)?;
                if n > r.remaining() as u64 {
                    return Err(rd_err("allocation list length exceeds code size", at));
                }
                let mut items = Vec::with_capacity(n as usize);
                let mut err: Option<CompileError> = None;
                let mut i = 0;
                while i < n {
                    match read_alloc_item(r, at) {
                        Ok(item) => {
                            items.push(item);
                            i += 1;
                        }
                        Err(e) => {
                            err = Some(e);
                            i = n;
                        }
                    }
                }
                match err {
                    Some(e) => Err(e),
                    None => Ok(BeamArg::AllocList(items)),
                }
            }
            4 => {
                let v = read_u_small(r)?;
                Ok(BeamArg::LiteralRef(to_u32(v, at)?))
            }
            5 => {
                // Same nesting guard as extended lists: a hostile chain of `z`/5 prefixes
                // would otherwise recurse once per input byte (stack exhaustion).
                if depth >= MAX_ARG_DEPTH {
                    return Err(rd_err("type-tagged operand nested too deeply", at));
                }
                let inner = read_arg(r, depth + 1)?;
                let ty = read_u_small(r)?;
                let type_idx = to_u32(ty, at)?;
                match inner {
                    BeamArg::XReg(x) => Ok(BeamArg::TypedReg {
                        reg: x,
                        is_y: false,
                        type_idx,
                    }),
                    BeamArg::YReg(y) => Ok(BeamArg::TypedReg {
                        reg: y,
                        is_y: true,
                        type_idx,
                    }),
                    _ => Err(rd_err("type-tagged operand is not a register", at)),
                }
            }
            _ => Err(rd_err("unknown extended tag", at)),
        }
    } else {
        let raw = read_int_payload(r, b, tag)?;
        if tag == TAG_I {
            return match raw {
                RawVal::Signed(v) => Ok(BeamArg::LiteralInt(v)),
                RawVal::Big(bytes) => Ok(BeamArg::BigInt(bytes)),
                RawVal::Small(v) => Ok(BeamArg::LiteralInt(v as i64)),
            };
        }
        let v = match raw {
            RawVal::Small(v) => v,
            RawVal::Big(bytes) if tag == TAG_U => return Ok(BeamArg::BigInt(bytes)),
            _ => return Err(rd_err("invalid operand payload", at)),
        };
        match tag {
            TAG_U => Ok(BeamArg::Unsigned(v)),
            TAG_A => {
                if v == 0 {
                    Ok(BeamArg::Nil)
                } else {
                    Ok(BeamArg::Atom(to_u32(v - 1, at)?))
                }
            }
            TAG_X => Ok(BeamArg::XReg(to_u32(v, at)?)),
            TAG_Y => Ok(BeamArg::YReg(to_u32(v, at)?)),
            TAG_F => Ok(BeamArg::Label(to_u32(v, at)?)),
            _ => Ok(BeamArg::Char(to_u32(v, at)?)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    /// A chain of `z`/5 (type-tagged register) prefixes must be rejected, not recursed into
    /// once per byte (stack exhaustion on hostile input).
    #[test]
    fn typed_register_chain_is_bounded() {
        let data = vec![0x57u8; 1 << 20];
        let mut r = Reader::new(&data);
        assert!(read_arg(&mut r, 0).is_err());
    }

    /// A chain of nested bignum length prefixes (`0xF8`) must be rejected, not recursed into.
    #[test]
    fn nested_bignum_length_is_rejected() {
        let data = vec![0xF8u8; 1 << 20];
        let mut r = Reader::new(&data);
        assert!(read_arg(&mut r, 0).is_err());
    }

    /// The legitimate encodings still decode: `{x,0}` typed as type 3, and a 9-byte bignum.
    #[test]
    fn typed_register_and_bignum_still_decode() {
        let data = [0x57u8, 0x03, 0x30];
        let mut r = Reader::new(&data);
        assert_eq!(
            read_arg(&mut r, 0).ok(),
            Some(BeamArg::TypedReg {
                reg: 0,
                is_y: false,
                type_idx: 3
            })
        );
        // `i` tag, len_code 7, nested count `u`=0 -> 9 bytes: 0x01 followed by eight 0x00.
        let mut big = vec![0xF9u8, 0x00, 0x01];
        big.resize(11, 0);
        let mut r = Reader::new(&big);
        let mut want = vec![0x01u8];
        want.resize(9, 0);
        assert_eq!(read_arg(&mut r, 0).ok(), Some(BeamArg::BigInt(want)));
    }

    #[test]
    fn push_u64_renders_decimal() {
        let mut s = String::new();
        push_u64(&mut s, 0);
        s.push(' ');
        push_u64(&mut s, u64::MAX);
        assert_eq!(s, "0 18446744073709551615");
    }
}
