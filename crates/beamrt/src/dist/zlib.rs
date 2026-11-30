//! Dependency-free zlib (RFC 1950) / DEFLATE (RFC 1951) for compressed ETF
//! (`term_to_binary(T, [compressed])`, tag 80).
//!
//! * [`inflate`] decodes stored, fixed-Huffman and dynamic-Huffman blocks.
//! * [`deflate`] emits fixed-Huffman blocks with hash-chain LZ77 matching.

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZError {
    Header,
    Truncated,
    BadBlock,
    BadCode,
    BadDistance,
    Checksum,
    TooLarge,
}

pub fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for chunk in data.chunks(5552) {
        for &x in chunk {
            a += x as u32;
            b += a;
        }
        a %= 65521;
        b %= 65521;
    }
    (b << 16) | a
}

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const CL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    bit: u32,
    nbits: u32,
}

impl<'a> BitReader<'a> {
    fn need(&mut self, n: u32) -> Result<(), ZError> {
        while self.nbits < n {
            let b = *self.data.get(self.pos).ok_or(ZError::Truncated)?;
            self.pos += 1;
            self.bit |= (b as u32) << self.nbits;
            self.nbits += 8;
        }
        Ok(())
    }
    fn bits(&mut self, n: u32) -> Result<u32, ZError> {
        if n == 0 {
            return Ok(0);
        }
        self.need(n)?;
        let v = self.bit & ((1u32 << n) - 1);
        self.bit >>= n;
        self.nbits -= n;
        Ok(v)
    }
    fn align(&mut self) {
        self.bit = 0;
        self.nbits = 0;
    }
}

/// Canonical Huffman decoder (counts per length + symbols sorted by code).
struct Huffman {
    counts: [u16; 16],
    symbols: Vec<u16>,
}

impl Huffman {
    fn new(lengths: &[u8]) -> Result<Self, ZError> {
        let mut counts = [0u16; 16];
        for &l in lengths {
            counts[l as usize] += 1;
        }
        counts[0] = 0;
        let mut left: i32 = 1;
        for &c in counts.iter().skip(1) {
            left = (left << 1) - c as i32;
            if left < 0 {
                return Err(ZError::BadCode);
            }
        }
        let mut offs = [0u16; 16];
        for i in 1..15 {
            offs[i + 1] = offs[i] + counts[i];
        }
        let mut symbols = vec![0u16; lengths.len()];
        for (sym, &l) in lengths.iter().enumerate() {
            if l != 0 {
                symbols[offs[l as usize] as usize] = sym as u16;
                offs[l as usize] += 1;
            }
        }
        Ok(Huffman { counts, symbols })
    }

    fn decode(&self, br: &mut BitReader) -> Result<u16, ZError> {
        let (mut code, mut first, mut index) = (0i32, 0i32, 0i32);
        for len in 1..16 {
            code |= br.bits(1)? as i32;
            let count = self.counts[len] as i32;
            if code - count < first {
                return Ok(self.symbols[(index + (code - first)) as usize]);
            }
            index += count;
            first += count;
            first <<= 1;
            code <<= 1;
        }
        Err(ZError::BadCode)
    }
}

fn fixed_tables() -> (Huffman, Huffman) {
    let mut l = [0u8; 288];
    l[..144].fill(8);
    l[144..256].fill(9);
    l[256..280].fill(7);
    l[280..].fill(8);
    (
        Huffman::new(&l).expect("fixed"),
        Huffman::new(&[5u8; 30]).expect("fixed"),
    )
}

/// Raw DEFLATE decode. Returns the output and the number of input bytes consumed.
pub fn inflate_raw(input: &[u8], limit: usize) -> Result<(Vec<u8>, usize), ZError> {
    let mut br = BitReader {
        data: input,
        pos: 0,
        bit: 0,
        nbits: 0,
    };
    let mut out: Vec<u8> = Vec::new();
    loop {
        let last = br.bits(1)?;
        let btype = br.bits(2)?;
        match btype {
            0 => {
                br.align();
                let p = br.pos;
                if p + 4 > input.len() {
                    return Err(ZError::Truncated);
                }
                let len = u16::from_le_bytes([input[p], input[p + 1]]) as usize;
                let nlen = u16::from_le_bytes([input[p + 2], input[p + 3]]) as usize;
                if len != !nlen & 0xFFFF {
                    return Err(ZError::BadBlock);
                }
                let s = p + 4;
                if s + len > input.len() {
                    return Err(ZError::Truncated);
                }
                if out.len() + len > limit {
                    return Err(ZError::TooLarge);
                }
                out.extend_from_slice(&input[s..s + len]);
                br.pos = s + len;
            }
            1 | 2 => {
                let (lit, dist) = if btype == 1 {
                    fixed_tables()
                } else {
                    let hlit = br.bits(5)? as usize + 257;
                    let hdist = br.bits(5)? as usize + 1;
                    let hclen = br.bits(4)? as usize + 4;
                    let mut cl = [0u8; 19];
                    for &idx in CL_ORDER.iter().take(hclen) {
                        cl[idx] = br.bits(3)? as u8;
                    }
                    let clh = Huffman::new(&cl)?;
                    let mut lens = vec![0u8; hlit + hdist];
                    let mut i = 0;
                    while i < hlit + hdist {
                        let sym = clh.decode(&mut br)?;
                        match sym {
                            0..=15 => {
                                lens[i] = sym as u8;
                                i += 1;
                            }
                            16 => {
                                if i == 0 {
                                    return Err(ZError::BadBlock);
                                }
                                let prev = lens[i - 1];
                                let n = 3 + br.bits(2)? as usize;
                                if i + n > lens.len() {
                                    return Err(ZError::BadBlock);
                                }
                                lens[i..i + n].fill(prev);
                                i += n;
                            }
                            17 | 18 => {
                                let n = if sym == 17 {
                                    3 + br.bits(3)?
                                } else {
                                    11 + br.bits(7)?
                                } as usize;
                                if i + n > lens.len() {
                                    return Err(ZError::BadBlock);
                                }
                                i += n;
                            }
                            _ => return Err(ZError::BadCode),
                        }
                    }
                    (Huffman::new(&lens[..hlit])?, Huffman::new(&lens[hlit..])?)
                };
                loop {
                    let sym = lit.decode(&mut br)? as usize;
                    if sym < 256 {
                        if out.len() >= limit {
                            return Err(ZError::TooLarge);
                        }
                        out.push(sym as u8);
                    } else if sym == 256 {
                        break;
                    } else {
                        let li = sym - 257;
                        if li >= 29 {
                            return Err(ZError::BadCode);
                        }
                        let len = LEN_BASE[li] as usize + br.bits(LEN_EXTRA[li] as u32)? as usize;
                        let di = dist.decode(&mut br)? as usize;
                        if di >= 30 {
                            return Err(ZError::BadDistance);
                        }
                        let d = DIST_BASE[di] as usize + br.bits(DIST_EXTRA[di] as u32)? as usize;
                        if d > out.len() {
                            return Err(ZError::BadDistance);
                        }
                        if out.len() + len > limit {
                            return Err(ZError::TooLarge);
                        }
                        let start = out.len() - d;
                        for k in 0..len {
                            let b = out[start + k];
                            out.push(b);
                        }
                    }
                }
            }
            _ => return Err(ZError::BadBlock),
        }
        if last == 1 {
            break;
        }
    }
    Ok((out, br.pos))
}

/// zlib-wrapped inflate with Adler-32 verification. `limit` bounds the output size.
pub fn inflate(input: &[u8], limit: usize) -> Result<Vec<u8>, ZError> {
    if input.len() < 6 {
        return Err(ZError::Truncated);
    }
    let (cmf, flg) = (input[0], input[1]);
    if cmf & 0x0F != 8 || !((cmf as u16) << 8 | flg as u16).is_multiple_of(31) || flg & 0x20 != 0 {
        return Err(ZError::Header);
    }
    let (out, used) = inflate_raw(&input[2..], limit)?;
    let p = 2 + used;
    if p + 4 > input.len() {
        return Err(ZError::Truncated);
    }
    let want = u32::from_be_bytes([input[p], input[p + 1], input[p + 2], input[p + 3]]);
    if want != adler32(&out) {
        return Err(ZError::Checksum);
    }
    Ok(out)
}

struct BitWriter {
    out: Vec<u8>,
    bit: u64,
    nbits: u32,
}

impl BitWriter {
    fn put(&mut self, v: u32, n: u32) {
        self.bit |= (v as u64) << self.nbits;
        self.nbits += n;
        while self.nbits >= 8 {
            self.out.push(self.bit as u8);
            self.bit >>= 8;
            self.nbits -= 8;
        }
    }
    /// Huffman codes are sent MSB-first.
    fn put_rev(&mut self, code: u32, len: u32) {
        let mut r = 0;
        for i in 0..len {
            r |= ((code >> i) & 1) << (len - 1 - i);
        }
        self.put(r, len);
    }
    fn flush(&mut self) {
        if self.nbits > 0 {
            self.out.push(self.bit as u8);
            self.bit = 0;
            self.nbits = 0;
        }
    }
}

fn put_lit(w: &mut BitWriter, sym: u32) {
    match sym {
        0..=143 => w.put_rev(0x30 + sym, 8),
        144..=255 => w.put_rev(0x190 + sym - 144, 9),
        256..=279 => w.put_rev(sym - 256, 7),
        _ => w.put_rev(0xC0 + sym - 280, 8),
    }
}

fn put_match(w: &mut BitWriter, len: usize, dist: usize) {
    let li = LEN_BASE
        .iter()
        .rposition(|&b| b as usize <= len)
        .expect("len >= 3");
    put_lit(w, 257 + li as u32);
    w.put((len - LEN_BASE[li] as usize) as u32, LEN_EXTRA[li] as u32);
    let di = DIST_BASE
        .iter()
        .rposition(|&b| b as usize <= dist)
        .expect("dist >= 1");
    w.put_rev(di as u32, 5);
    w.put(
        (dist - DIST_BASE[di] as usize) as u32,
        DIST_EXTRA[di] as u32,
    );
}

/// zlib-wrapped DEFLATE (single fixed-Huffman block, 32 KiB window, hash chains).
pub fn deflate(data: &[u8]) -> Vec<u8> {
    const WINDOW: usize = 32 * 1024;
    const HASH_BITS: u32 = 15;
    const MAX_CHAIN: usize = 64;
    let mut w = BitWriter {
        out: vec![0x78, 0x9C],
        bit: 0,
        nbits: 0,
    };
    w.put(1, 1); // BFINAL
    w.put(1, 2); // fixed Huffman
    let mut head = vec![usize::MAX; 1 << HASH_BITS];
    let mut prev = vec![usize::MAX; data.len()];
    let hash = |i: usize| -> usize {
        let v = (data[i] as u32) << 16 | (data[i + 1] as u32) << 8 | data[i + 2] as u32;
        (v.wrapping_mul(2_654_435_761) >> (32 - HASH_BITS)) as usize
    };
    let mut i = 0;
    while i < data.len() {
        let mut best_len = 0;
        let mut best_dist = 0;
        if i + 3 <= data.len() {
            let h = hash(i);
            let mut cand = head[h];
            let mut chain = 0;
            while cand != usize::MAX && i - cand <= WINDOW && chain < MAX_CHAIN {
                let max = (data.len() - i).min(258);
                let mut l = 0;
                while l < max && data[cand + l] == data[i + l] {
                    l += 1;
                }
                if l > best_len {
                    best_len = l;
                    best_dist = i - cand;
                    if l == max {
                        break;
                    }
                }
                cand = prev[cand];
                chain += 1;
            }
        }
        let step = if best_len >= 3 {
            put_match(&mut w, best_len, best_dist);
            best_len
        } else {
            put_lit(&mut w, data[i] as u32);
            1
        };
        for (k, slot) in prev.iter_mut().enumerate().skip(i).take(step) {
            if k + 3 <= data.len() {
                let h = hash(k);
                *slot = head[h];
                head[h] = k;
            }
        }
        i += step;
    }
    put_lit(&mut w, 256);
    w.flush();
    let mut out = w.out;
    out.extend_from_slice(&adler32(data).to_be_bytes());
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip() {
        let mut data = Vec::new();
        for i in 0..20000u32 {
            data.extend_from_slice(format!("term-{} ", i % 97).as_bytes());
        }
        let z = deflate(&data);
        assert!(z.len() < data.len() / 4);
        assert_eq!(inflate(&z, usize::MAX).unwrap(), data);
        assert_eq!(inflate(&deflate(b""), 10).unwrap(), b"");
    }
}
