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
        digits[n] = b'0' + (x % 10) as u8;
        x /= 10;
        n += 1;
    }
    while n > 0 {
        s.push(digits[n - 1] as char);
        n -= 1;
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
    /// Tag `i` value outside the `i64` range: big-endian two's-complement bytes (minimal).
    Big(Vec<u8>),
}

/// Decode the integer payload of a compact term whose first byte `b` was already consumed.
pub fn read_int_payload(r: &mut Reader, b: u8, tag: u8) -> Result<RawVal, CompileError> {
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
        let lb = r.u8()?;
        if (lb & 0x07) != TAG_U {
            return Err(rd_err("bignum length must be u-tagged", start));
        }
        let inner = read_int_payload(r, lb, TAG_U)?;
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
        let mut out = Vec::with_capacity(n);
        let mut i = first;
        while i < bytes.len() {
            out.push(bytes[i]);
            i += 1;
        }
        Ok(RawVal::Big(out))
    } else {
        // Unsigned: strip leading zero bytes; must fit in 64 bits.
        let mut first = 0;
        while first < bytes.len() && bytes[first] == 0 {
            first += 1;
        }
        if bytes.len() - first > 8 {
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
                let mut i = 0;
                while i < n {
                    elems.push(read_arg(r, depth + 1)?);
                    i += 1;
                }
                Ok(BeamArg::List(elems))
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
                let mut i = 0;
                while i < n {
                    let kind = read_u_small(r)?;
                    let count = read_u_small(r)?;
                    if kind > 2 {
                        return Err(rd_err("invalid allocation list kind", at));
                    }
                    items.push((kind as u32, to_u32(count, at)?));
                    i += 1;
                }
                Ok(BeamArg::AllocList(items))
            }
            4 => {
                let v = read_u_small(r)?;
                Ok(BeamArg::LiteralRef(to_u32(v, at)?))
            }
            5 => {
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
