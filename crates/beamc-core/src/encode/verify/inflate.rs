//! Bounded zlib (RFC 1950) / DEFLATE (RFC 1951) decoder for `verify_object_tables` (V1.7d)
//! and BEAM `LitT` (`beam::inflate`): the driver compresses some object tables (`obj_stackmap`,
//! `obj_pcln`, `obj_literals`, `obj_startup`), and the checker decodes the final section bytes
//! itself independently of the driver's compressor.
//!
//! Fail-closed and bounded: any malformed input, an output longer than `max_out`, trailing
//! bytes or a wrong Adler-32 is `None`. Every loop is bounded by the input length, the output
//! bound or a constant. Written in the Aeneas subset (no closures, no early return or `?`
//! inside loops) after the structure of zlib's `puff.c`.

use alloc::vec::Vec;

/// Bit reader state: `pos` is the next bit (LSB first within each byte); `window` is the
/// largest back-reference distance the stream's header allows (`1 << (CINFO + 8)`).
struct Bits {
    pos: usize,
    ok: bool,
    window: usize,
}

/// `n` (≤ 16) bits, LSB first; marks the reader failed past the end of `input`.
fn get_bits(input: &[u8], b: &mut Bits, n: u32) -> u32 {
    let mut v: u32 = 0;
    let mut i: u32 = 0;
    while i < n && b.ok {
        let byte = b.pos / 8;
        if byte < input.len() {
            let bit = (input[byte] >> (b.pos % 8)) & 1;
            v = v | (u32::from(bit) << i);
            b.pos += 1;
        } else {
            b.ok = false;
        }
        i += 1;
    }
    v
}

/// Canonical Huffman table: `count[len]` codes of each length, `symbol` sorted by code.
struct Huffman {
    count: Vec<u16>,
    symbol: Vec<u16>,
}

/// Which code a table is for, for zlib's completeness rule (`inflate_table`): over-subscribed
/// codes are always rejected; an incomplete code-length code is rejected; an incomplete
/// literal/length or distance code is rejected unless it is a single code of length 1 (or has
/// no codes at all). The fixed tables (RFC 1951 3.2.6) are built as given.
const CODE_LENGTHS: u8 = 0;
const LENS_OR_DISTS: u8 = 1;
const FIXED: u8 = 2;

/// Build a table from code lengths (`lengths[s]` for symbol `s`). `None` if over-subscribed,
/// or incomplete where zlib rejects it (`kind`).
fn build(lengths: &[u8], kind: u8) -> Option<Huffman> {
    let mut count: Vec<u16> = Vec::new();
    count.resize(16, 0);
    let mut s = 0;
    while s < lengths.len() {
        let l = lengths[s] as usize;
        if l < 16 {
            count[l] += 1;
        }
        s += 1;
    }
    let mut ok = true;
    let mut left: i32 = 1;
    let mut max = 0;
    let mut len = 1;
    while len < 16 && ok {
        left = left * 2 - count[len] as i32;
        if left < 0 {
            ok = false;
        }
        if count[len] != 0 {
            max = len;
        }
        len += 1;
    }
    if ok && left > 0 && max != 0 && kind != FIXED && (kind == CODE_LENGTHS || max != 1) {
        ok = false;
    }
    let mut offs: Vec<u16> = Vec::new();
    offs.resize(16, 0);
    len = 1;
    while len < 15 {
        offs[len + 1] = offs[len] + count[len];
        len += 1;
    }
    let mut symbol: Vec<u16> = Vec::new();
    symbol.resize(lengths.len(), 0);
    s = 0;
    while s < lengths.len() {
        let l = lengths[s] as usize;
        if l != 0 && l < 16 {
            let at = offs[l] as usize;
            if at < symbol.len() {
                symbol[at] = s as u16;
            }
            offs[l] += 1;
        }
        s += 1;
    }
    if ok {
        Some(Huffman { count, symbol })
    } else {
        None
    }
}

/// Decode one symbol (`None` on an invalid code or the end of the input).
fn decode(input: &[u8], b: &mut Bits, h: &Huffman) -> Option<u16> {
    let mut code: i32 = 0;
    let mut first: i32 = 0;
    let mut index: i32 = 0;
    let mut len = 1;
    let mut found: Option<u16> = None;
    while len < 16 && found.is_none() && b.ok {
        code = code | get_bits(input, b, 1) as i32;
        let count = h.count[len] as i32;
        if code - count < first {
            let at = (index + (code - first)) as usize;
            if at < h.symbol.len() {
                found = Some(h.symbol[at]);
            } else {
                b.ok = false;
            }
        } else {
            index += count;
            first += count;
            first = first * 2;
            code = code * 2;
            len += 1;
        }
    }
    if b.ok {
        found
    } else {
        None
    }
}

const LEN_BASE: [u16; 29] =
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA: [u8; 29] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097,
    6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] =
    [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

/// Copy `len` bytes from `dist` back (overlap allowed); false if before the output, beyond the
/// window, or over `max_out`.
fn copy_back(out: &mut Vec<u8>, dist: usize, len: usize, max_out: usize, window: usize) -> bool {
    if dist == 0 || dist > out.len() || dist > window || out.len() + len > max_out {
        return false;
    }
    let mut k = 0;
    while k < len {
        let byte = out[out.len() - dist];
        out.push(byte);
        k += 1;
    }
    true
}

/// One Huffman-coded block body (until the end-of-block symbol).
fn codes(input: &[u8], b: &mut Bits, lit: &Huffman, dist: &Huffman, out: &mut Vec<u8>, max_out: usize) -> bool {
    let mut ok = true;
    let mut done = false;
    while ok && !done {
        match decode(input, b, lit) {
            None => ok = false,
            Some(sym) => {
                if sym < 256 {
                    if out.len() < max_out {
                        out.push(sym as u8);
                    } else {
                        ok = false;
                    }
                } else if sym == 256 {
                    done = true;
                } else {
                    ok = length_distance(input, b, dist, sym, out, max_out);
                }
            }
        }
    }
    ok
}

/// A length symbol (`257..=285`) followed by its distance code.
fn length_distance(input: &[u8], b: &mut Bits, dist: &Huffman, sym: u16, out: &mut Vec<u8>, max_out: usize) -> bool {
    let li = (sym - 257) as usize;
    if li >= 29 {
        return false;
    }
    let len = LEN_BASE[li] as usize + get_bits(input, b, u32::from(LEN_EXTRA[li])) as usize;
    match decode(input, b, dist) {
        None => false,
        Some(ds) => {
            let di = ds as usize;
            if di >= 30 {
                return false;
            }
            let d = DIST_BASE[di] as usize + get_bits(input, b, u32::from(DIST_EXTRA[di])) as usize;
            b.ok && copy_back(out, d, len, max_out, b.window)
        }
    }
}

/// The fixed literal/length and distance tables (RFC 1951 3.2.6).
fn fixed_tables() -> Option<(Huffman, Huffman)> {
    let mut l: Vec<u8> = Vec::new();
    l.resize(288, 8);
    let mut s = 144;
    while s < 256 {
        l[s] = 9;
        s += 1;
    }
    while s < 280 {
        l[s] = 7;
        s += 1;
    }
    let mut d: Vec<u8> = Vec::new();
    d.resize(30, 5);
    match (build(&l, FIXED), build(&d, FIXED)) {
        (Some(a), Some(c)) => Some((a, c)),
        _ => None,
    }
}

const CL_ORDER: [u8; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/// Read the code lengths of a dynamic block (RFC 1951 3.2.7).
fn dynamic_tables(input: &[u8], b: &mut Bits) -> Option<(Huffman, Huffman)> {
    let nlen = get_bits(input, b, 5) as usize + 257;
    let ndist = get_bits(input, b, 5) as usize + 1;
    let ncode = get_bits(input, b, 4) as usize + 4;
    if !b.ok || nlen > 286 || ndist > 30 {
        return None;
    }
    let mut cl: Vec<u8> = Vec::new();
    cl.resize(19, 0);
    let mut i = 0;
    while i < ncode {
        cl[CL_ORDER[i] as usize] = get_bits(input, b, 3) as u8;
        i += 1;
    }
    let lencode = build(&cl, CODE_LENGTHS)?;
    let mut lengths: Vec<u8> = Vec::new();
    lengths.resize(nlen + ndist, 0);
    let ok = read_lengths(input, b, &lencode, &mut lengths);
    if !ok || lengths[256] == 0 {
        return None;
    }
    let mut lit_l: Vec<u8> = Vec::new();
    let mut dist_l: Vec<u8> = Vec::new();
    i = 0;
    while i < nlen + ndist {
        if i < nlen {
            lit_l.push(lengths[i]);
        } else {
            dist_l.push(lengths[i]);
        }
        i += 1;
    }
    match (build(&lit_l, LENS_OR_DISTS), build(&dist_l, LENS_OR_DISTS)) {
        (Some(a), Some(c)) => Some((a, c)),
        _ => None,
    }
}

/// Fill `lengths` with run-length coded code lengths; false on a malformed run.
// `&mut Vec` rather than `&mut [u8]`: Aeneas `-loops-to-rec` (used by the `beam` slice)
// rejects index-assignment loops on a mutably borrowed slice parameter.
fn read_lengths(input: &[u8], b: &mut Bits, lencode: &Huffman, lengths: &mut Vec<u8>) -> bool {
    let mut at = 0;
    let mut ok = true;
    while at < lengths.len() && ok {
        match decode(input, b, lencode) {
            None => ok = false,
            Some(sym) => {
                if sym < 16 {
                    lengths[at] = sym as u8;
                    at += 1;
                } else {
                    let (value, rep) = if sym == 16 {
                        if at == 0 {
                            ok = false;
                            (0, 0)
                        } else {
                            (lengths[at - 1], 3 + get_bits(input, b, 2) as usize)
                        }
                    } else if sym == 17 {
                        (0, 3 + get_bits(input, b, 3) as usize)
                    } else {
                        (0, 11 + get_bits(input, b, 7) as usize)
                    };
                    if at + rep > lengths.len() {
                        ok = false;
                    }
                    let mut k = 0;
                    while ok && k < rep {
                        lengths[at] = value;
                        at += 1;
                        k += 1;
                    }
                }
            }
        }
    }
    ok && b.ok
}

/// A stored block: byte-aligned `LEN`, `NLEN`, then `LEN` raw bytes.
fn stored(input: &[u8], b: &mut Bits, out: &mut Vec<u8>, max_out: usize) -> bool {
    let start = b.pos.div_ceil(8);
    if start + 4 > input.len() {
        return false;
    }
    let len = usize::from(input[start]) | (usize::from(input[start + 1]) << 8);
    let nlen = usize::from(input[start + 2]) | (usize::from(input[start + 3]) << 8);
    if len != (!nlen & 0xffff) || start + 4 + len > input.len() || out.len() + len > max_out {
        return false;
    }
    let mut k = 0;
    while k < len {
        out.push(input[start + 4 + k]);
        k += 1;
    }
    b.pos = (start + 4 + len) * 8;
    true
}

/// One block (header already read); false on any error.
fn block(input: &[u8], b: &mut Bits, kind: u32, out: &mut Vec<u8>, max_out: usize) -> bool {
    if kind == 0 {
        stored(input, b, out, max_out)
    } else if kind == 1 {
        match fixed_tables() {
            Some((l, d)) => codes(input, b, &l, &d, out, max_out),
            None => false,
        }
    } else if kind == 2 {
        match dynamic_tables(input, b) {
            Some((l, d)) => codes(input, b, &l, &d, out, max_out),
            None => false,
        }
    } else {
        false
    }
}

/// Raw DEFLATE stream starting at byte `start`; returns the output and the byte just past the
/// final block.
fn inflate_raw(input: &[u8], start: usize, max_out: usize, window: usize) -> Option<(Vec<u8>, usize)> {
    let mut b = Bits { pos: start * 8, ok: true, window };
    let mut out: Vec<u8> = Vec::new();
    let mut last = false;
    let mut ok = true;
    while ok && !last {
        last = get_bits(input, &mut b, 1) == 1;
        let kind = get_bits(input, &mut b, 2);
        ok = b.ok && block(input, &mut b, kind, &mut out, max_out);
    }
    if ok && b.ok {
        Some((out, b.pos.div_ceil(8)))
    } else {
        None
    }
}

/// Adler-32 of `data`.
pub(super) fn adler32(data: &[u8]) -> u32 {
    let mut a: u32 = 1;
    let mut s: u32 = 0;
    let mut i = 0;
    while i < data.len() {
        a = (a + u32::from(data[i])) % 65521;
        s = (s + a) % 65521;
        i += 1;
    }
    (s << 16) | a
}

/// Decode one complete zlib stream (header, DEFLATE body, Adler-32 trailer) with at most
/// `max_out` output bytes. Returns `(output, consumed_bytes)`.
///
/// When `enforce_cinfo_window` is `true`, back-reference distances are bounded by the header's
/// `CINFO` window (`1 << (CINFO + 8)`); when `false`, they are bounded by the RFC 1951 maximum
/// DEFLATE window (`32768`).
pub(crate) fn inflate_zlib_prefix(
    input: &[u8],
    max_out: usize,
    enforce_cinfo_window: bool,
) -> Option<(Vec<u8>, usize)> {
    if input.len() < 6 {
        return None;
    }
    let cmf = u32::from(input[0]);
    let flg = u32::from(input[1]);
    if cmf & 0x0f != 8 || cmf >> 4 > 7 || (cmf * 256 + flg) % 31 != 0 || flg & 0x20 != 0 {
        return None;
    }
    let window = if enforce_cinfo_window {
        1usize << ((cmf >> 4) + 8)
    } else {
        32_768
    };
    let (out, end) = inflate_raw(input, 2, max_out, window)?;
    if end + 4 > input.len() {
        return None;
    }
    let want = (u32::from(input[end]) << 24)
        | (u32::from(input[end + 1]) << 16)
        | (u32::from(input[end + 2]) << 8)
        | u32::from(input[end + 3]);
    if want == adler32(&out) {
        Some((out, end + 4))
    } else {
        None
    }
}

/// A complete zlib stream: header (deflate, no preset dictionary), data, Adler-32 trailer, and
/// nothing after it. The output must be at most `max_out` bytes.
pub fn inflate_zlib(input: &[u8], max_out: usize) -> Option<Vec<u8>> {
    let (out, consumed) = inflate_zlib_prefix(input, max_out, true)?;
    if consumed == input.len() {
        Some(out)
    } else {
        None
    }
}
