//! Minimal pure-Rust `no_std` zlib (RFC 1950) + DEFLATE (RFC 1951) decoder.
//!
//! Only used for the legacy (OTP <= 27, or `+compressed_literals`) zlib-compressed `LitT`
//! chunk. Written in the Aeneas-extractable subset: flat arrays, index loops, no closures.
//! The output size is capped by the caller-provided expected size (decompression bombs are
//! rejected) and the Adler-32 trailer is verified.

use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

const MAXBITS: usize = 15;
const MAXLCODES: usize = 288;
const MAXDCODES: usize = 30;

const LBASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEXT: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DBASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DEXT: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const CLEN_ORDER: [u8; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

fn inflate_err(msg: &str) -> CompileError {
    CompileError::new("beam_inflate", String::from(msg))
}

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    bitbuf: u32,
    bitcnt: u32,
}

impl<'a> BitReader<'a> {
    fn bits(&mut self, need: u32) -> Result<u32, CompileError> {
        let mut val = self.bitbuf;
        // No early return from the loop (Aeneas): a short stream sets `short` and stops it.
        let mut short = false;
        while !short && self.bitcnt < need {
            if self.pos >= self.data.len() {
                short = true;
            } else {
                val |= (self.data[self.pos] as u32) << self.bitcnt;
                self.pos += 1;
                self.bitcnt += 8;
            }
        }
        if short {
            return Err(inflate_err("unexpected end of deflate stream"));
        }
        let mask: u32 = if need >= 32 {
            0xFFFF_FFFF
        } else {
            (1u32 << need) - 1
        };
        let next_buf = if need >= 32 { 0 } else { val >> need };
        self.bitbuf = next_buf;
        self.bitcnt -= need;
        Ok(val & mask)
    }

    fn align_to_byte(&mut self) {
        self.bitbuf = 0;
        self.bitcnt = 0;
    }
}

struct Huffman {
    count: [u16; MAXBITS + 1],
    symbol: [u16; MAXLCODES],
}

impl Huffman {
    fn new() -> Self {
        Huffman {
            count: [0; MAXBITS + 1],
            symbol: [0; MAXLCODES],
        }
    }
}

/// Build canonical Huffman decoding tables. Returns `left` (0 = complete code, > 0 incomplete).
fn construct(h: &mut Huffman, lengths: &[u8], n: usize) -> Result<i32, CompileError> {
    let mut len = 0;
    while len <= MAXBITS {
        h.count[len] = 0;
        len += 1;
    }
    let mut bad = false;
    let mut sym = 0;
    while !bad && sym < n {
        let l = lengths[sym] as usize;
        if l > MAXBITS {
            bad = true;
        } else {
            h.count[l] += 1;
            sym += 1;
        }
    }
    if bad {
        return Err(inflate_err("invalid code length"));
    }
    if h.count[0] as usize == n {
        return Ok(0);
    }
    let mut left: i32 = 1;
    len = 1;
    while !bad && len <= MAXBITS {
        left <<= 1;
        left -= h.count[len] as i32;
        if left < 0 {
            bad = true;
        } else {
            len += 1;
        }
    }
    if bad {
        return Err(inflate_err("over-subscribed huffman code"));
    }
    let mut offs: [u16; MAXBITS + 1] = [0; MAXBITS + 1];
    len = 1;
    while len < MAXBITS {
        offs[len + 1] = offs[len] + h.count[len];
        len += 1;
    }
    sym = 0;
    while sym < n {
        let l = lengths[sym] as usize;
        if l != 0 {
            h.symbol[offs[l] as usize] = sym as u16;
            offs[l] += 1;
        }
        sym += 1;
    }
    Ok(left)
}

fn decode_sym(br: &mut BitReader, h: &Huffman) -> Result<u16, CompileError> {
    let mut code: i32 = 0;
    let mut first: i32 = 0;
    let mut index: i32 = 0;
    let mut len = 1;
    let mut result: Option<u16> = None;
    let mut err: Option<CompileError> = None;
    let mut stop = false;
    while !stop && len <= MAXBITS {
        match br.bits(1) {
            Ok(bit) => {
                code |= bit as i32;
                let count = h.count[len] as i32;
                if code - count < first {
                    result = Some(h.symbol[(index + (code - first)) as usize]);
                    stop = true;
                } else {
                    index += count;
                    first += count;
                    first <<= 1;
                    code <<= 1;
                    len += 1;
                }
            }
            Err(e) => {
                err = Some(e);
                stop = true;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    match result {
        Some(s) => Ok(s),
        None => Err(inflate_err("invalid huffman code")),
    }
}

/// Decode one literal/length symbol (and its copy); `Ok(true)` at end-of-block.
fn inflate_code(
    br: &mut BitReader,
    out: &mut Vec<u8>,
    limit: usize,
    lencode: &Huffman,
    distcode: &Huffman,
) -> Result<bool, CompileError> {
    let sym = decode_sym(br, lencode)? as usize;
    if sym < 256 {
        if out.len() >= limit {
            return Err(inflate_err("inflated data exceeds declared size"));
        }
        out.push(sym as u8);
        Ok(false)
    } else if sym == 256 {
        Ok(true)
    } else {
        let li = sym - 257;
        if li >= 29 {
            return Err(inflate_err("invalid length symbol"));
        }
        let len = LBASE[li] as usize + br.bits(LEXT[li] as u32)? as usize;
        let ds = decode_sym(br, distcode)? as usize;
        if ds >= 30 {
            return Err(inflate_err("invalid distance symbol"));
        }
        let dist = DBASE[ds] as usize + br.bits(DEXT[ds] as u32)? as usize;
        if dist > out.len() {
            return Err(inflate_err("distance too far back"));
        }
        if out.len() + len > limit {
            return Err(inflate_err("inflated data exceeds declared size"));
        }
        let mut k = 0;
        while k < len {
            let b = out[out.len() - dist];
            out.push(b);
            k += 1;
        }
        Ok(false)
    }
}

fn inflate_codes(
    br: &mut BitReader,
    out: &mut Vec<u8>,
    limit: usize,
    lencode: &Huffman,
    distcode: &Huffman,
) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut done = false;
    while !done {
        match inflate_code(br, out, limit, lencode, distcode) {
            Ok(end) => done = end,
            Err(e) => {
                err = Some(e);
                done = true;
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn inflate_stored(br: &mut BitReader, out: &mut Vec<u8>, limit: usize) -> Result<(), CompileError> {
    br.align_to_byte();
    if br.pos + 4 > br.data.len() {
        return Err(inflate_err("truncated stored block header"));
    }
    let len = br.data[br.pos] as usize | ((br.data[br.pos + 1] as usize) << 8);
    let nlen = br.data[br.pos + 2] as usize | ((br.data[br.pos + 3] as usize) << 8);
    if len != (!nlen & 0xFFFF) {
        return Err(inflate_err("stored block length mismatch"));
    }
    br.pos += 4;
    if br.pos + len > br.data.len() {
        return Err(inflate_err("truncated stored block"));
    }
    if out.len() + len > limit {
        return Err(inflate_err("inflated data exceeds declared size"));
    }
    let mut k = 0;
    while k < len {
        out.push(br.data[br.pos + k]);
        k += 1;
    }
    br.pos += len;
    Ok(())
}

fn inflate_fixed(br: &mut BitReader, out: &mut Vec<u8>, limit: usize) -> Result<(), CompileError> {
    let mut lengths: [u8; MAXLCODES] = [0; MAXLCODES];
    let mut sym = 0;
    while sym < MAXLCODES {
        lengths[sym] = if sym < 144 {
            8
        } else if sym < 256 {
            9
        } else if sym < 280 {
            7
        } else {
            8
        };
        sym += 1;
    }
    let mut lencode = Huffman::new();
    construct(&mut lencode, &lengths, MAXLCODES)?;
    let dlens: [u8; MAXDCODES] = [5; MAXDCODES];
    let mut distcode = Huffman::new();
    construct(&mut distcode, &dlens, MAXDCODES)?;
    inflate_codes(br, out, limit, &lencode, &distcode)
}

/// Decode one code-length symbol of a dynamic block header into `lengths[index..]`;
/// returns the next index (`<= total`).
// `&mut Vec` rather than `&mut [u8]`: Aeneas cannot translate the index-assignment loop
// below on a mutably borrowed slice parameter ("Unimplemented").
#[allow(clippy::ptr_arg)]
fn code_lengths_step(
    br: &mut BitReader,
    lencode: &Huffman,
    lengths: &mut Vec<u8>,
    index: usize,
    total: usize,
) -> Result<usize, CompileError> {
    let sym = decode_sym(br, lencode)?;
    if sym < 16 {
        lengths[index] = sym as u8;
        return Ok(index + 1);
    }
    let mut fill: u8 = 0;
    let rep: usize;
    if sym == 16 {
        if index == 0 {
            return Err(inflate_err("repeat with no previous length"));
        }
        fill = lengths[index - 1];
        rep = 3 + br.bits(2)? as usize;
    } else if sym == 17 {
        rep = 3 + br.bits(3)? as usize;
    } else {
        rep = 11 + br.bits(7)? as usize;
    }
    if index + rep > total {
        return Err(inflate_err("too many code lengths"));
    }
    let mut i = index;
    let mut k = 0;
    while k < rep {
        lengths[i] = fill;
        i += 1;
        k += 1;
    }
    Ok(i)
}

fn inflate_dynamic(
    br: &mut BitReader,
    out: &mut Vec<u8>,
    limit: usize,
) -> Result<(), CompileError> {
    let nlen = br.bits(5)? as usize + 257;
    let ndist = br.bits(5)? as usize + 1;
    let ncode = br.bits(4)? as usize + 4;
    if nlen > 286 || ndist > MAXDCODES {
        return Err(inflate_err("bad dynamic block counts"));
    }
    let mut lengths: Vec<u8> = Vec::new();
    lengths.resize(MAXLCODES + MAXDCODES, 0);
    let mut err: Option<CompileError> = None;
    let mut index = 0;
    while index < ncode {
        match br.bits(3) {
            Ok(v) => {
                lengths[CLEN_ORDER[index] as usize] = v as u8;
                index += 1;
            }
            Err(e) => {
                err = Some(e);
                index = ncode;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    let mut lencode = Huffman::new();
    let left = construct(&mut lencode, &lengths, 19)?;
    if left != 0 {
        return Err(inflate_err("incomplete code-length code"));
    }
    index = 0;
    while index < nlen + ndist {
        match code_lengths_step(br, &lencode, &mut lengths, index, nlen + ndist) {
            Ok(next) => index = next,
            Err(e) => {
                err = Some(e);
                index = nlen + ndist;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    if lengths[256] == 0 {
        return Err(inflate_err("missing end-of-block code"));
    }
    let left_l = construct(&mut lencode, &lengths, nlen)?;
    if left_l < 0 || (left_l > 0 && nlen - lencode.count[0] as usize != 1) {
        return Err(inflate_err("incomplete literal/length code"));
    }
    let mut dl: [u8; MAXDCODES] = [0; MAXDCODES];
    let mut d = 0;
    while d < ndist {
        dl[d] = lengths[nlen + d];
        d += 1;
    }
    let mut distcode = Huffman::new();
    let left_d = construct(&mut distcode, &dl, ndist)?;
    if left_d < 0 || (left_d > 0 && ndist - distcode.count[0] as usize != 1) {
        return Err(inflate_err("incomplete distance code"));
    }
    inflate_codes(br, out, limit, &lencode, &distcode)
}

fn adler32(data: &[u8]) -> u32 {
    let mut a: u32 = 1;
    let mut b: u32 = 0;
    let mut i = 0;
    while i < data.len() {
        a = (a + data[i] as u32) % 65521;
        b = (b + a) % 65521;
        i += 1;
    }
    (b << 16) | a
}

/// One DEFLATE block; returns its `BFINAL` bit.
fn inflate_block(
    br: &mut BitReader,
    out: &mut Vec<u8>,
    limit: usize,
) -> Result<bool, CompileError> {
    let last = br.bits(1)? == 1;
    let btype = br.bits(2)?;
    if btype == 0 {
        inflate_stored(br, out, limit)?;
    } else if btype == 1 {
        inflate_fixed(br, out, limit)?;
    } else if btype == 2 {
        inflate_dynamic(br, out, limit)?;
    } else {
        return Err(inflate_err("invalid deflate block type"));
    }
    Ok(last)
}

/// Decompress a zlib stream whose decompressed size must be exactly `expected_len` bytes.
pub fn zlib_decompress(data: &[u8], expected_len: usize) -> Result<Vec<u8>, CompileError> {
    if data.len() < 6 {
        return Err(inflate_err("zlib stream too short"));
    }
    let cmf = data[0] as u32;
    let flg = data[1] as u32;
    if (cmf & 0x0F) != 8 || (cmf >> 4) > 7 || ((cmf << 8) | flg) % 31 != 0 {
        return Err(inflate_err("bad zlib header"));
    }
    if (flg & 0x20) != 0 {
        return Err(inflate_err("zlib preset dictionary not supported"));
    }
    let mut br = BitReader {
        data,
        pos: 2,
        bitbuf: 0,
        bitcnt: 0,
    };
    // `expected_len` is untrusted: it bounds the output but must not drive an upfront allocation.
    let initial = if expected_len > 65536 {
        65536
    } else {
        expected_len
    };
    let mut out: Vec<u8> = Vec::with_capacity(initial);
    let mut err: Option<CompileError> = None;
    let mut last = false;
    while !last {
        match inflate_block(&mut br, &mut out, expected_len) {
            Ok(l) => last = l,
            Err(e) => {
                err = Some(e);
                last = true;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    br.align_to_byte();
    if br.pos + 4 > data.len() {
        return Err(inflate_err("missing adler32 trailer"));
    }
    let want = ((data[br.pos] as u32) << 24)
        | ((data[br.pos + 1] as u32) << 16)
        | ((data[br.pos + 2] as u32) << 8)
        | (data[br.pos + 3] as u32);
    if adler32(&out) != want {
        return Err(inflate_err("adler32 mismatch"));
    }
    if out.len() != expected_len {
        return Err(inflate_err("inflated size differs from declared size"));
    }
    Ok(out)
}
