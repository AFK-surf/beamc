//! Erlang External Term Format (ETF) decoder for `LitT` literals, the `Meta`/`Attr`/`CInf`
//! chunks and native-record default values.
//!
//! Decodes into a flat, index-addressed node arena (`EtfTerm.nodes`); children always precede
//! their parents, and `EtfTerm.root` is the index of the top-level term. Atoms are kept as
//! UTF-8 strings (literal atoms need not appear in the module's `AtU8` table).
//!
//! Only literal-capable terms are accepted: pids, ports, references and local funs cannot
//! appear in compiled literals and are rejected with `CompileError`. The legacy textual
//! `FLOAT_EXT` (tag 99) is rejected because `beamc-core` never performs float arithmetic; a
//! `NEW_FLOAT_EXT` holding an infinity or a NaN is rejected too (OTP float terms are finite).

use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

/// Maximum nesting depth accepted while decoding (guards the recursive decoder's stack).
pub const MAX_ETF_DEPTH: u32 = 4096;

/// Largest integer in 64-bit words, as OTP 29's `BIG_ARITY_MAX` on 64-bit targets
/// (`erts/emulator/beam/erl_term.h:466`) and beamrt's `bignum::BIG_ARITY_MAX`.
pub const BIG_ARITY_MAX: usize = 65535;

/// Largest bignum magnitude in bytes a literal may encode. OTP's loader refuses a literal
/// chunk whose `LARGE_BIG_EXT` byte count is larger, before looking at the digits
/// (`external.c:6146` `decoded_size`: `n > BIG_ARITY_MAX*sizeof(ErtsDigit)` → error;
/// `beam_file.c:1428-1429` literal chunk: `LoadAssert(term_size >= 0)`).
pub const MAX_BIG_BYTES: usize = BIG_ARITY_MAX * 8;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EtfNode {
    /// Integer that fits in `i64`.
    Int(i64),
    /// Integer outside the `i64` range: sign + little-endian magnitude (no trailing zero bytes).
    BigInt {
        negative: bool,
        magnitude_le: Vec<u8>,
    },
    Atom(String),
    Nil,
    /// IEEE-754 binary64 bit pattern.
    FloatBits(u64),
    Tuple(Vec<u32>),
    Cons {
        head: u32,
        tail: u32,
    },
    /// Bitstring: `bytes` holds `ceil(bit_size / 8)` bytes.
    Binary {
        bytes: Vec<u8>,
        bit_size: u64,
    },
    /// Map with keys/values in ETF order.
    Map {
        keys: Vec<u32>,
        values: Vec<u32>,
    },
    /// External fun `fun M:F/A`.
    Export {
        module: u32,
        function: u32,
        arity: u32,
    },
    /// OTP 29 native record value (EEP-79): `module`/`name` are atom nodes.
    NativeRecord {
        flags: u8,
        module: u32,
        name: u32,
        keys: Vec<u32>,
        values: Vec<u32>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EtfTerm {
    pub nodes: Vec<EtfNode>,
    pub root: u32,
}

fn etf_err(msg: &str) -> CompileError {
    CompileError::new("beam_etf", String::from(msg))
}

struct EtfReader<'a> {
    data: &'a [u8],
    pos: usize,
    nodes: Vec<EtfNode>,
}

impl<'a> EtfReader<'a> {
    fn u8(&mut self) -> Result<u8, CompileError> {
        if self.pos >= self.data.len() {
            return Err(etf_err("truncated term"));
        }
        let b = self.data[self.pos];
        self.pos += 1;
        Ok(b)
    }

    fn u16(&mut self) -> Result<u32, CompileError> {
        let hi = self.u8()? as u32;
        let lo = self.u8()? as u32;
        Ok((hi << 8) | lo)
    }

    fn u32(&mut self) -> Result<u32, CompileError> {
        let a = self.u16()?;
        let b = self.u16()?;
        Ok((a << 16) | b)
    }

    fn take(&mut self, n: usize) -> Result<Vec<u8>, CompileError> {
        if n > self.data.len() - self.pos {
            return Err(etf_err("truncated term payload"));
        }
        let mut v = Vec::with_capacity(n);
        let mut i = 0;
        while i < n {
            v.push(self.data[self.pos + i]);
            i += 1;
        }
        self.pos += n;
        Ok(v)
    }

    fn push(&mut self, node: EtfNode) -> u32 {
        self.nodes.push(node);
        (self.nodes.len() - 1) as u32
    }

    /// Bound element counts by remaining input (each element needs >= 1 byte).
    fn check_count(&self, n: u64) -> Result<(), CompileError> {
        if n > (self.data.len() - self.pos) as u64 {
            Err(etf_err("element count exceeds input size"))
        } else {
            Ok(())
        }
    }

    fn atom_text(&mut self, len: usize, latin1: bool) -> Result<String, CompileError> {
        let raw = self.take(len)?;
        if latin1 {
            Ok(latin1_to_string(&raw))
        } else {
            match String::from_utf8(raw) {
                Ok(s) => Ok(s),
                Err(_) => Err(etf_err("invalid UTF-8 atom")),
            }
        }
    }

    fn big(&mut self, n: usize) -> Result<u32, CompileError> {
        if n > MAX_BIG_BYTES {
            return Err(etf_err("bignum exceeds the integer size limit"));
        }
        let sign = self.u8()?;
        if sign > 1 {
            return Err(etf_err("invalid bignum sign"));
        }
        let mag = self.take(n)?;
        let mut len = mag.len();
        while len > 0 && mag[len - 1] == 0 {
            len -= 1;
        }
        // Fold into i64 when it fits.
        if len <= 8 {
            let mut v: u64 = 0;
            let mut i = len;
            while i > 0 {
                v = (v << 8) | mag[i - 1] as u64;
                i -= 1;
            }
            if sign == 0 && v <= i64::MAX as u64 {
                return Ok(self.push(EtfNode::Int(v as i64)));
            }
            if sign == 1 && v <= (i64::MAX as u64) + 1 {
                let neg = if v == (i64::MAX as u64) + 1 {
                    i64::MIN
                } else {
                    -(v as i64)
                };
                return Ok(self.push(EtfNode::Int(neg)));
            }
        }
        let mut trimmed = Vec::with_capacity(len);
        let mut i = 0;
        while i < len {
            trimmed.push(mag[i]);
            i += 1;
        }
        Ok(self.push(EtfNode::BigInt {
            negative: sign == 1,
            magnitude_le: trimmed,
        }))
    }

    fn atom_node(&mut self, depth: u32) -> Result<u32, CompileError> {
        let idx = self.term(depth)?;
        match self.nodes[idx as usize] {
            EtfNode::Atom(_) => Ok(idx),
            _ => Err(etf_err("expected atom")),
        }
    }

    /// `n` consecutive terms (first error wins; no early return from the loop for Aeneas).
    fn terms(&mut self, n: u32, depth: u32) -> Result<Vec<u32>, CompileError> {
        let mut out = Vec::with_capacity(n as usize);
        let mut err: Option<CompileError> = None;
        let mut i = 0;
        while i < n {
            match self.term(depth) {
                Ok(t) => {
                    out.push(t);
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
            None => Ok(out),
        }
    }

    /// `n` consecutive atom terms.
    fn atom_nodes(&mut self, n: u32, depth: u32) -> Result<Vec<u32>, CompileError> {
        let mut out = Vec::with_capacity(n as usize);
        let mut err: Option<CompileError> = None;
        let mut i = 0;
        while i < n {
            match self.atom_node(depth) {
                Ok(t) => {
                    out.push(t);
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
            None => Ok(out),
        }
    }

    /// `n` consecutive key/value term pairs of a map.
    fn map_pairs(&mut self, n: u32, depth: u32) -> Result<(Vec<u32>, Vec<u32>), CompileError> {
        let mut keys = Vec::with_capacity(n as usize);
        let mut values = Vec::with_capacity(n as usize);
        let mut err: Option<CompileError> = None;
        let mut i = 0;
        while i < n {
            match self.term(depth) {
                Ok(k) => {
                    keys.push(k);
                    match self.term(depth) {
                        Ok(v) => {
                            values.push(v);
                            i += 1;
                        }
                        Err(e) => {
                            err = Some(e);
                            i = n;
                        }
                    }
                }
                Err(e) => {
                    err = Some(e);
                    i = n;
                }
            }
        }
        match err {
            Some(e) => Err(e),
            None => Ok((keys, values)),
        }
    }

    fn term(&mut self, depth: u32) -> Result<u32, CompileError> {
        if depth > MAX_ETF_DEPTH {
            return Err(etf_err("term nesting too deep"));
        }
        let tag = self.u8()?;
        match tag {
            97 => {
                let v = self.u8()? as i64;
                Ok(self.push(EtfNode::Int(v)))
            }
            98 => {
                let v = self.u32()? as i32 as i64;
                Ok(self.push(EtfNode::Int(v)))
            }
            70 => {
                let hi = self.u32()? as u64;
                let lo = self.u32()? as u64;
                let bits = (hi << 32) | lo;
                // OTP never encodes an infinity or a NaN (a float term is always finite), and the
                // reference semantics' float operations assume finite operands.
                if (bits >> 52) & 0x7FF == 0x7FF {
                    Err(etf_err("non-finite NEW_FLOAT_EXT literal"))
                } else {
                    Ok(self.push(EtfNode::FloatBits(bits)))
                }
            }
            100 | 118 => {
                let len = self.u16()? as usize;
                let s = self.atom_text(len, tag == 100)?;
                Ok(self.push(EtfNode::Atom(s)))
            }
            115 | 119 => {
                let len = self.u8()? as usize;
                let s = self.atom_text(len, tag == 115)?;
                Ok(self.push(EtfNode::Atom(s)))
            }
            104 | 105 => {
                let arity = if tag == 104 {
                    self.u8()? as u32
                } else {
                    self.u32()?
                };
                self.check_count(arity as u64)?;
                let elems = self.terms(arity, depth + 1)?;
                Ok(self.push(EtfNode::Tuple(elems)))
            }
            106 => Ok(self.push(EtfNode::Nil)),
            107 => {
                let len = self.u16()? as usize;
                let bytes = self.take(len)?;
                let mut tail = self.push(EtfNode::Nil);
                let mut i = len;
                while i > 0 {
                    let h = self.push(EtfNode::Int(bytes[i - 1] as i64));
                    tail = self.push(EtfNode::Cons { head: h, tail });
                    i -= 1;
                }
                Ok(tail)
            }
            108 => {
                let len = self.u32()?;
                self.check_count(len as u64)?;
                let elems = self.terms(len, depth + 1)?;
                let mut tail = self.term(depth + 1)?;
                let mut j = elems.len();
                while j > 0 {
                    tail = self.push(EtfNode::Cons {
                        head: elems[j - 1],
                        tail,
                    });
                    j -= 1;
                }
                Ok(tail)
            }
            109 => {
                let len = self.u32()? as usize;
                let bytes = self.take(len)?;
                Ok(self.push(EtfNode::Binary {
                    bytes,
                    bit_size: (len as u64) * 8,
                }))
            }
            77 => {
                let len = self.u32()? as usize;
                let bits = self.u8()? as u64;
                let empty = len == 0 && bits == 0;
                if !empty && (bits == 0 || bits > 8 || len == 0) {
                    return Err(etf_err("invalid BIT_BINARY_EXT"));
                }
                let bytes = self.take(len)?;
                let bit_size = if len == 0 {
                    0
                } else {
                    (len as u64 - 1) * 8 + bits
                };
                Ok(self.push(EtfNode::Binary { bytes, bit_size }))
            }
            110 => {
                let n = self.u8()? as usize;
                self.big(n)
            }
            111 => {
                let n = self.u32()? as usize;
                self.big(n)
            }
            113 => {
                let m = self.atom_node(depth + 1)?;
                let f = self.atom_node(depth + 1)?;
                let a = self.term(depth + 1)?;
                let arity = match self.nodes[a as usize] {
                    EtfNode::Int(v) => {
                        if v < 0 || v > 255 {
                            return Err(etf_err("invalid export arity"));
                        }
                        v as u32
                    }
                    _ => return Err(etf_err("invalid export arity")),
                };
                Ok(self.push(EtfNode::Export {
                    module: m,
                    function: f,
                    arity,
                }))
            }
            116 => {
                let n = self.u32()?;
                self.check_count(n as u64)?;
                let (keys, values) = self.map_pairs(n, depth + 1)?;
                Ok(self.push(EtfNode::Map { keys, values }))
            }
            67 => {
                let n = self.u32()?;
                self.check_count(n as u64)?;
                let flags = self.u8()?;
                let module = self.atom_node(depth + 1)?;
                let name = self.atom_node(depth + 1)?;
                let keys = self.atom_nodes(n, depth + 1)?;
                let values = self.terms(n, depth + 1)?;
                Ok(self.push(EtfNode::NativeRecord {
                    flags,
                    module,
                    name,
                    keys,
                    values,
                }))
            }
            99 => Err(etf_err("legacy textual FLOAT_EXT literal not supported")),
            _ => Err(etf_err("unsupported or non-literal ETF tag")),
        }
    }
}

pub fn latin1_to_string(raw: &[u8]) -> String {
    let mut s = String::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        // Latin-1 code points 0x00..=0xFF map 1:1 onto U+0000..=U+00FF.
        s.push(char::from(raw[i]));
        i += 1;
    }
    s
}

/// Decode a complete `term_to_binary/1` encoding (leading version byte 131). Compressed
/// (`80`) terms are rejected: the compiler never emits them in BEAM chunks.
pub fn decode_etf(bytes: &[u8]) -> Result<EtfTerm, CompileError> {
    if bytes.is_empty() || bytes[0] != 131 {
        return Err(etf_err("missing ETF version byte 131"));
    }
    let mut r = EtfReader {
        data: bytes,
        pos: 1,
        nodes: Vec::new(),
    };
    let root = r.term(0)?;
    if r.pos != bytes.len() {
        return Err(etf_err("trailing bytes after term"));
    }
    Ok(EtfTerm {
        nodes: r.nodes,
        root,
    })
}
