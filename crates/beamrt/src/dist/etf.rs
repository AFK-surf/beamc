//! OTP 29 External Term Format (version 131) encoder/decoder.

use super::zlib;
use crate::nif::atom;
use crate::nif::heap::{self, Heap, Term, View, NIL};

pub const VERSION: u8 = 131;
pub const COMPRESSED: u8 = 80;
pub const NEW_FLOAT_EXT: u8 = 70;
pub const BIT_BINARY_EXT: u8 = 77;
pub const ATOM_CACHE_REF: u8 = 82;
pub const NEW_PID_EXT: u8 = 88;
pub const NEW_PORT_EXT: u8 = 89;
pub const NEWER_REFERENCE_EXT: u8 = 90;
pub const SMALL_INTEGER_EXT: u8 = 97;
pub const INTEGER_EXT: u8 = 98;
pub const FLOAT_EXT: u8 = 99;
pub const ATOM_EXT: u8 = 100;
pub const REFERENCE_EXT: u8 = 101;
pub const PORT_EXT: u8 = 102;
pub const PID_EXT: u8 = 103;
pub const SMALL_TUPLE_EXT: u8 = 104;
pub const LARGE_TUPLE_EXT: u8 = 105;
pub const NIL_EXT: u8 = 106;
pub const STRING_EXT: u8 = 107;
pub const LIST_EXT: u8 = 108;
pub const BINARY_EXT: u8 = 109;
pub const SMALL_BIG_EXT: u8 = 110;
pub const LARGE_BIG_EXT: u8 = 111;
pub const NEW_FUN_EXT: u8 = 112;
pub const EXPORT_EXT: u8 = 113;
pub const NEW_REFERENCE_EXT: u8 = 114;
pub const SMALL_ATOM_EXT: u8 = 115;
pub const MAP_EXT: u8 = 116;
pub const FUN_EXT: u8 = 117;
pub const ATOM_UTF8_EXT: u8 = 118;
pub const SMALL_ATOM_UTF8_EXT: u8 = 119;
pub const V4_PORT_EXT: u8 = 120;
pub const LOCAL_EXT: u8 = 121;

/// Nesting limit for decoding untrusted input.
pub const MAX_DEPTH: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EtfError {
    BadVersion(u8),
    Truncated,
    BadTag(u8),
    BadAtom,
    UnknownAtom(String),
    BadCompressed,
    TooDeep,
    Unencodable(String),
    Trailing,
}

impl core::fmt::Display for EtfError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for EtfError {}

// ---------------------------------------------------------------------------
// Local node identity (for pids/ports/refs)
// ---------------------------------------------------------------------------

/// Node name + creation used to externalize local pids/ports/refs.
pub fn local_node() -> (Term, u32) {
    super::local_node_identity()
}

fn local_pid_parts(id: u64) -> (u32, u32) {
    ((id & 0xFFFF_FFFF) as u32, (id >> 32) as u32)
}

// ---------------------------------------------------------------------------
// Encoding
// ---------------------------------------------------------------------------

/// Encoding options (`term_to_binary/2`).
#[derive(Debug, Clone, Copy, Default)]
pub struct EncodeOpts {
    /// `{compressed, Level}` — any non-zero level enables zlib compression.
    pub compressed: bool,
}

pub fn encode(t: Term) -> Result<Vec<u8>, EtfError> {
    encode_with(t, EncodeOpts::default())
}

pub fn encode_with(t: Term, opts: EncodeOpts) -> Result<Vec<u8>, EtfError> {
    let mut body = Vec::with_capacity(64);
    encode_term(t, &mut body)?;
    let mut out = Vec::with_capacity(body.len() + 6);
    out.push(VERSION);
    if opts.compressed {
        let z = zlib::deflate(&body);
        if z.len() + 5 < body.len() {
            out.push(COMPRESSED);
            out.extend_from_slice(&(body.len() as u32).to_be_bytes());
            out.extend_from_slice(&z);
            return Ok(out);
        }
    }
    out.extend_from_slice(&body);
    Ok(out)
}

/// Appends the encoding of `t` without the version byte (dist payloads).
pub fn encode_term(t: Term, out: &mut Vec<u8>) -> Result<(), EtfError> {
    match heap::view(t) {
        View::Small(v) => encode_int(v as i128, out),
        View::Big { neg, limbs } => {
            let mut mag: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
            while mag.last() == Some(&0) {
                mag.pop();
            }
            if mag.len() <= 255 {
                out.push(SMALL_BIG_EXT);
                out.push(mag.len() as u8);
            } else {
                out.push(LARGE_BIG_EXT);
                out.extend_from_slice(&(mag.len() as u32).to_be_bytes());
            }
            out.push(neg as u8);
            out.extend_from_slice(&mag);
        }
        View::Float(f) => {
            out.push(NEW_FLOAT_EXT);
            out.extend_from_slice(&f.to_bits().to_be_bytes());
        }
        View::Atom(a) => encode_atom(atom::name(a).unwrap_or(""), out),
        View::Nil => out.push(NIL_EXT),
        View::Cons(..) => encode_list(t, out)?,
        View::Tuple(e) => {
            if e.len() <= 255 {
                out.push(SMALL_TUPLE_EXT);
                out.push(e.len() as u8);
            } else {
                out.push(LARGE_TUPLE_EXT);
                out.extend_from_slice(&(e.len() as u32).to_be_bytes());
            }
            for &x in e {
                encode_term(x, out)?;
            }
        }
        View::Map { keys, vals } => {
            out.push(MAP_EXT);
            out.extend_from_slice(&(keys.len() as u32).to_be_bytes());
            for i in 0..keys.len() {
                encode_term(keys[i], out)?;
                encode_term(vals[i], out)?;
            }
        }
        View::Binary { data, bits, .. } => {
            let nbytes = bits.div_ceil(8);
            // SAFETY: binary references `nbytes` bytes.
            let b = unsafe { core::slice::from_raw_parts(data, nbytes) };
            if bits % 8 == 0 {
                out.push(BINARY_EXT);
                out.extend_from_slice(&(nbytes as u32).to_be_bytes());
                out.extend_from_slice(b);
            } else {
                out.push(BIT_BINARY_EXT);
                out.extend_from_slice(&(nbytes as u32).to_be_bytes());
                let tail_bits = (bits % 8) as u8;
                out.push(tail_bits);
                out.extend_from_slice(&b[..nbytes - 1]);
                out.push(b[nbytes - 1] & (0xFFu8 << (8 - tail_bits)));
            }
        }
        View::LocalPid(id) => {
            let (node, creation) = local_node();
            let (i, s) = local_pid_parts(id);
            encode_pid(node, i, s, creation, out);
        }
        View::ExtPid {
            node,
            id,
            serial,
            creation,
        } => encode_pid(node, id, serial, creation, out),
        View::LocalPort(id) => {
            let (node, creation) = local_node();
            encode_port(node, id, creation, out);
        }
        View::ExtPort { node, id, creation } => encode_port(node, id, creation, out),
        View::LocalRef(w) => {
            let (node, creation) = local_node();
            let words: Vec<u32> = w.iter().map(|&x| x as u32).collect();
            encode_ref(node, creation, &words, out);
        }
        View::ExtRef {
            node,
            creation,
            words,
        } => {
            let words: Vec<u32> = words.iter().map(|&x| x as u32).collect();
            encode_ref(node, creation, &words, out);
        }
        View::Resource(r) => {
            // Resources travel as opaque references (like ERTS magic refs off-node).
            let (node, creation) = local_node();
            let id = unsafe { crate::nif::resource::serial_id(r) };
            encode_ref(
                node,
                creation,
                &[id as u32, (id >> 32) as u32, 0xFFFF_FFFF],
                out,
            );
        }
        View::Export {
            module,
            function,
            arity,
        } => {
            out.push(EXPORT_EXT);
            encode_term(module, out)?;
            encode_term(function, out)?;
            out.push(SMALL_INTEGER_EXT);
            out.push(arity);
        }
        View::Fun { words } => {
            let start = out.len();
            out.push(NEW_FUN_EXT);
            out.extend_from_slice(&[0; 4]);
            out.push(words[0] as u8);
            out.extend_from_slice(&words[1].to_be_bytes());
            out.extend_from_slice(&words[2].to_be_bytes());
            out.extend_from_slice(&(words[3] as u32).to_be_bytes());
            out.extend_from_slice(&((words.len() - 8) as u32).to_be_bytes());
            encode_term(words[4], out)?;
            encode_term(words[5], out)?;
            encode_term(words[6], out)?;
            encode_term(words[7], out)?;
            for &f in &words[8..] {
                encode_term(f, out)?;
            }
            let size = (out.len() - start - 1) as u32;
            out[start + 1..start + 5].copy_from_slice(&size.to_be_bytes());
        }
        View::NonValue | View::Unknown(_) => {
            return Err(EtfError::Unencodable(heap::format_term(t)))
        }
    }
    Ok(())
}

fn encode_int(v: i128, out: &mut Vec<u8>) {
    if (0..=255).contains(&v) {
        out.push(SMALL_INTEGER_EXT);
        out.push(v as u8);
    } else if (i32::MIN as i128..=i32::MAX as i128).contains(&v) {
        out.push(INTEGER_EXT);
        out.extend_from_slice(&(v as i32).to_be_bytes());
    } else {
        let mut mag = v.unsigned_abs().to_le_bytes().to_vec();
        while mag.last() == Some(&0) {
            mag.pop();
        }
        out.push(SMALL_BIG_EXT);
        out.push(mag.len() as u8);
        out.push((v < 0) as u8);
        out.extend_from_slice(&mag);
    }
}

pub fn encode_atom(name: &str, out: &mut Vec<u8>) {
    let b = name.as_bytes();
    if b.len() <= 255 {
        out.push(SMALL_ATOM_UTF8_EXT);
        out.push(b.len() as u8);
    } else {
        out.push(ATOM_UTF8_EXT);
        out.extend_from_slice(&(b.len() as u16).to_be_bytes());
    }
    out.extend_from_slice(b);
}

fn encode_pid(node: Term, id: u32, serial: u32, creation: u32, out: &mut Vec<u8>) {
    out.push(NEW_PID_EXT);
    encode_atom(heap::atom_text(node).unwrap_or(""), out);
    out.extend_from_slice(&id.to_be_bytes());
    out.extend_from_slice(&serial.to_be_bytes());
    out.extend_from_slice(&creation.to_be_bytes());
}

fn encode_port(node: Term, id: u64, creation: u32, out: &mut Vec<u8>) {
    if id <= u32::MAX as u64 {
        out.push(NEW_PORT_EXT);
        encode_atom(heap::atom_text(node).unwrap_or(""), out);
        out.extend_from_slice(&(id as u32).to_be_bytes());
    } else {
        out.push(V4_PORT_EXT);
        encode_atom(heap::atom_text(node).unwrap_or(""), out);
        out.extend_from_slice(&id.to_be_bytes());
    }
    out.extend_from_slice(&creation.to_be_bytes());
}

fn encode_ref(node: Term, creation: u32, words: &[u32], out: &mut Vec<u8>) {
    out.push(NEWER_REFERENCE_EXT);
    out.extend_from_slice(&(words.len() as u16).to_be_bytes());
    encode_atom(heap::atom_text(node).unwrap_or(""), out);
    out.extend_from_slice(&creation.to_be_bytes());
    for w in words {
        out.extend_from_slice(&w.to_be_bytes());
    }
}

fn encode_list(t: Term, out: &mut Vec<u8>) -> Result<(), EtfError> {
    let mut items = Vec::new();
    let mut cur = t;
    let mut bytes_ok = true;
    while heap::is_list(cur) {
        let (h, tl) = heap::cons_parts(cur);
        if !(heap::is_small(h) && (0..=255).contains(&heap::small_value(h))) {
            bytes_ok = false;
        }
        items.push(h);
        cur = tl;
    }
    if cur == NIL && bytes_ok && items.len() <= 65535 {
        out.push(STRING_EXT);
        out.extend_from_slice(&(items.len() as u16).to_be_bytes());
        out.extend(items.iter().map(|&i| heap::small_value(i) as u8));
        return Ok(());
    }
    out.push(LIST_EXT);
    out.extend_from_slice(&(items.len() as u32).to_be_bytes());
    for i in items {
        encode_term(i, out)?;
    }
    encode_term(cur, out)
}

// ---------------------------------------------------------------------------
// Decoding
// ---------------------------------------------------------------------------

/// Decoding context.
pub struct Decoder<'a, 'h> {
    pub data: &'a [u8],
    pub pos: usize,
    pub heap: &'h mut Heap,
    /// `binary_to_term(B, [safe])`: refuse to create new atoms.
    pub safe: bool,
    /// Atom cache from a distribution header (`ATOM_CACHE_REF`).
    pub atom_cache: Option<&'a [Term]>,
}

impl<'a, 'h> Decoder<'a, 'h> {
    pub fn new(data: &'a [u8], heap: &'h mut Heap) -> Self {
        Decoder {
            data,
            pos: 0,
            heap,
            safe: false,
            atom_cache: None,
        }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], EtfError> {
        let end = self.pos.checked_add(n).ok_or(EtfError::Truncated)?;
        if end > self.data.len() {
            return Err(EtfError::Truncated);
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> Result<u8, EtfError> {
        Ok(self.take(1)?[0])
    }
    fn u16(&mut self) -> Result<u16, EtfError> {
        let b = self.take(2)?;
        Ok(u16::from_be_bytes([b[0], b[1]]))
    }
    fn u32(&mut self) -> Result<u32, EtfError> {
        let b = self.take(4)?;
        Ok(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
    }
    fn u64(&mut self) -> Result<u64, EtfError> {
        let b = self.take(8)?;
        Ok(u64::from_be_bytes(b.try_into().expect("8")))
    }

    fn make_atom(&mut self, text: &str) -> Result<Term, EtfError> {
        if self.safe {
            match atom::lookup(text) {
                Some(id) => Ok(heap::atom_term(id)),
                None => Err(EtfError::UnknownAtom(text.to_owned())),
            }
        } else {
            atom::intern(text)
                .map(heap::atom_term)
                .map_err(|_| EtfError::BadAtom)
        }
    }

    fn atom_body(&mut self, tag: u8) -> Result<Term, EtfError> {
        let (len, utf8) = match tag {
            ATOM_EXT => (self.u16()? as usize, false),
            SMALL_ATOM_EXT => (self.u8()? as usize, false),
            ATOM_UTF8_EXT => (self.u16()? as usize, true),
            SMALL_ATOM_UTF8_EXT => (self.u8()? as usize, true),
            _ => return Err(EtfError::BadTag(tag)),
        };
        let raw = self.take(len)?;
        let text = if utf8 {
            core::str::from_utf8(raw)
                .map_err(|_| EtfError::BadAtom)?
                .to_owned()
        } else {
            atom::latin1_to_string(raw)
        };
        self.make_atom(&text)
    }

    /// Decodes an atom (any atom encoding, or a cache reference).
    pub fn atom(&mut self) -> Result<Term, EtfError> {
        let tag = self.u8()?;
        if tag == ATOM_CACHE_REF {
            let idx = self.u8()? as usize;
            return self
                .atom_cache
                .and_then(|c| c.get(idx).copied())
                .ok_or(EtfError::BadAtom);
        }
        self.atom_body(tag)
    }

    fn int_or_atom_small(&mut self) -> Result<Term, EtfError> {
        self.term(1)
    }

    fn localize_pid(&mut self, node: Term, id: u32, serial: u32, creation: u32) -> Term {
        let (ln, lc) = local_node();
        if node == ln && creation == lc {
            heap::local_pid((serial as u64) << 32 | id as u64)
        } else {
            self.heap.ext_pid(node, id, serial, creation)
        }
    }

    fn localize_port(&mut self, node: Term, id: u64, creation: u32) -> Term {
        let (ln, lc) = local_node();
        if node == ln && creation == lc {
            heap::local_port(id)
        } else {
            self.heap.ext_port(node, id, creation)
        }
    }

    fn localize_ref(&mut self, node: Term, creation: u32, words: &[u32]) -> Term {
        let (ln, lc) = local_node();
        if node == ln && creation == lc {
            if let [lo, hi, 0xFFFF_FFFF] = *words {
                let id = u64::from(lo) | (u64::from(hi) << 32);
                if let Some(resource) = crate::nif::resource::acquire_ref(id) {
                    return unsafe {
                        let term = self.heap.resource(resource);
                        crate::nif::resource::release(resource);
                        term
                    };
                }
            }
            self.heap.local_ref(words)
        } else {
            self.heap.ext_ref(node, creation, words)
        }
    }

    /// Decodes one term (no version byte).
    pub fn term(&mut self, depth: usize) -> Result<Term, EtfError> {
        if depth > MAX_DEPTH {
            return Err(EtfError::TooDeep);
        }
        let tag = self.u8()?;
        Ok(match tag {
            SMALL_INTEGER_EXT => heap::small(self.u8()? as i64),
            INTEGER_EXT => heap::small(self.u32()? as i32 as i64),
            SMALL_BIG_EXT | LARGE_BIG_EXT => {
                let n = if tag == SMALL_BIG_EXT {
                    self.u8()? as usize
                } else {
                    self.u32()? as usize
                };
                let neg = self.u8()? != 0;
                let raw = self.take(n)?;
                let limbs: Vec<u64> = raw
                    .chunks(8)
                    .map(|c| {
                        let mut w = [0u8; 8];
                        w[..c.len()].copy_from_slice(c);
                        u64::from_le_bytes(w)
                    })
                    .collect();
                self.heap.big_from_mag(neg, &limbs)
            }
            NEW_FLOAT_EXT => {
                let f = f64::from_bits(self.u64()?);
                self.heap.float(f)
            }
            FLOAT_EXT => {
                let raw = self.take(31)?;
                let s = core::str::from_utf8(raw).map_err(|_| EtfError::BadTag(tag))?;
                let f: f64 = s
                    .trim_end_matches('\0')
                    .trim()
                    .parse()
                    .map_err(|_| EtfError::BadTag(tag))?;
                self.heap.float(f)
            }
            ATOM_EXT | SMALL_ATOM_EXT | ATOM_UTF8_EXT | SMALL_ATOM_UTF8_EXT => {
                self.atom_body(tag)?
            }
            ATOM_CACHE_REF => {
                let idx = self.u8()? as usize;
                self.atom_cache
                    .and_then(|c| c.get(idx).copied())
                    .ok_or(EtfError::BadAtom)?
            }
            SMALL_TUPLE_EXT | LARGE_TUPLE_EXT => {
                let n = if tag == SMALL_TUPLE_EXT {
                    self.u8()? as usize
                } else {
                    self.u32()? as usize
                };
                if n > self.data.len() - self.pos {
                    return Err(EtfError::Truncated);
                }
                let mut v = Vec::with_capacity(n);
                for _ in 0..n {
                    v.push(self.term(depth + 1)?);
                }
                self.heap.tuple(&v)
            }
            NIL_EXT => NIL,
            STRING_EXT => {
                let n = self.u16()? as usize;
                let raw = self.take(n)?;
                self.heap.string(raw)
            }
            LIST_EXT => {
                let n = self.u32()? as usize;
                if n > self.data.len() - self.pos {
                    return Err(EtfError::Truncated);
                }
                let mut v = Vec::with_capacity(n);
                for _ in 0..n {
                    v.push(self.term(depth + 1)?);
                }
                let tail = self.term(depth + 1)?;
                self.heap.list_with_tail(&v, tail)
            }
            BINARY_EXT => {
                let n = self.u32()? as usize;
                let raw = self.take(n)?;
                self.heap.binary(raw)
            }
            BIT_BINARY_EXT => {
                let n = self.u32()? as usize;
                let bits = self.u8()? as usize;
                if n == 0 || bits == 0 || bits > 8 {
                    if n == 0 {
                        return Ok(self.heap.binary(&[]));
                    }
                    return Err(EtfError::BadTag(tag));
                }
                let raw = self.take(n)?;
                self.heap.bitstring(raw, (n - 1) * 8 + bits)
            }
            MAP_EXT => {
                let n = self.u32()? as usize;
                // Each pair needs at least two bytes: never trust the wire length for capacity.
                if n > (self.data.len() - self.pos) / 2 {
                    return Err(EtfError::Truncated);
                }
                let mut pairs = Vec::with_capacity(n);
                for _ in 0..n {
                    let k = self.term(depth + 1)?;
                    let v = self.term(depth + 1)?;
                    pairs.push((k, v));
                }
                self.heap.map(&pairs, false).ok_or(EtfError::BadTag(tag))?
            }
            PID_EXT | NEW_PID_EXT => {
                let node = self.atom()?;
                let id = self.u32()?;
                let serial = self.u32()?;
                let creation = if tag == PID_EXT {
                    self.u8()? as u32
                } else {
                    self.u32()?
                };
                self.localize_pid(node, id, serial, creation)
            }
            PORT_EXT | NEW_PORT_EXT | V4_PORT_EXT => {
                let node = self.atom()?;
                let id = if tag == V4_PORT_EXT {
                    self.u64()?
                } else {
                    self.u32()? as u64
                };
                let creation = if tag == PORT_EXT {
                    self.u8()? as u32
                } else {
                    self.u32()?
                };
                self.localize_port(node, id, creation)
            }
            REFERENCE_EXT => {
                let node = self.atom()?;
                let id = self.u32()?;
                let creation = self.u8()? as u32;
                self.localize_ref(node, creation, &[id])
            }
            NEW_REFERENCE_EXT | NEWER_REFERENCE_EXT => {
                let n = self.u16()? as usize;
                if n == 0 || n > 5 {
                    return Err(EtfError::BadTag(tag));
                }
                let node = self.atom()?;
                let creation = if tag == NEW_REFERENCE_EXT {
                    self.u8()? as u32
                } else {
                    self.u32()?
                };
                let mut w = Vec::with_capacity(n);
                for _ in 0..n {
                    w.push(self.u32()?);
                }
                self.localize_ref(node, creation, &w)
            }
            EXPORT_EXT => {
                let m = self.atom()?;
                let f = self.atom()?;
                let a = self.int_or_atom_small()?;
                if !heap::is_small(a) || !(0..=255).contains(&heap::small_value(a)) {
                    return Err(EtfError::BadTag(tag));
                }
                self.heap.export(m, f, heap::small_value(a) as u8)
            }
            NEW_FUN_EXT => {
                let size = self.u32()? as usize;
                let start = self.pos;
                let arity = self.u8()?;
                let uniq: [u8; 16] = self.take(16)?.try_into().expect("16");
                let index = self.u32()?;
                let nfree = self.u32()? as usize;
                let module = self.atom()?;
                let old_index = self.term(depth + 1)?;
                let old_uniq = self.term(depth + 1)?;
                let pid = self.term(depth + 1)?;
                if nfree > self.data.len() - self.pos {
                    return Err(EtfError::Truncated);
                }
                let mut free = Vec::with_capacity(nfree);
                for _ in 0..nfree {
                    free.push(self.term(depth + 1)?);
                }
                if self.pos - start + 1 != size {
                    return Err(EtfError::BadTag(tag));
                }
                self.heap
                    .fun(arity, uniq, index, module, old_index, old_uniq, pid, &free)
            }
            other => return Err(EtfError::BadTag(other)),
        })
    }
}

/// `binary_to_term/1,2` returning the term and the number of bytes consumed.
pub fn decode_prefix(data: &[u8], h: &mut Heap, safe: bool) -> Result<(Term, usize), EtfError> {
    if data.is_empty() {
        return Err(EtfError::Truncated);
    }
    if data[0] != VERSION {
        return Err(EtfError::BadVersion(data[0]));
    }
    if data.get(1) == Some(&COMPRESSED) {
        if data.len() < 6 {
            return Err(EtfError::Truncated);
        }
        let size = u32::from_be_bytes([data[2], data[3], data[4], data[5]]) as usize;
        let raw = zlib::inflate(&data[6..], size).map_err(|_| EtfError::BadCompressed)?;
        if raw.len() != size {
            return Err(EtfError::BadCompressed);
        }
        let mut d = Decoder::new(&raw, h);
        d.safe = safe;
        let t = d.term(0)?;
        if d.pos != raw.len() {
            return Err(EtfError::Trailing);
        }
        return Ok((t, data.len()));
    }
    let mut d = Decoder::new(data, h);
    d.safe = safe;
    d.pos = 1;
    let t = d.term(0)?;
    Ok((t, d.pos))
}

/// `binary_to_term/1`: the whole input must be one term.
pub fn decode(data: &[u8], h: &mut Heap) -> Result<Term, EtfError> {
    let (t, used) = decode_prefix(data, h, false)?;
    if used != data.len() {
        return Err(EtfError::Trailing);
    }
    Ok(t)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_core_tags() {
        let mut h = Heap::new();
        let big = h.int128(-(1i128 << 100));
        let f = h.float(-2.5);
        let bin = h.binary(b"abc");
        let bits = h.bitstring(&[0b1010_0000], 3);
        let s = h.string(b"hi");
        let l = h.list_with_tail(&[heap::mk_atom("x"), heap::small(-1)], heap::small(7));
        let m = h
            .map(&[(heap::mk_atom("k"), heap::small(70000))], true)
            .unwrap();
        let ex = h.export(heap::mk_atom("lists"), heap::mk_atom("map"), 2);
        let r = h.local_ref(&[1, 2, 3]);
        let p = heap::local_pid(42);
        let t = h.tuple(&[
            big,
            f,
            bin,
            bits,
            s,
            l,
            m,
            ex,
            r,
            p,
            NIL,
            heap::mk_atom("é"),
        ]);
        let enc = encode(t).unwrap();
        let mut h2 = Heap::new();
        let back = decode(&enc, &mut h2).unwrap();
        assert_eq!(heap::format_term(back), heap::format_term(t));
        assert!(heap::eq_exact(back, t));
        let z = encode_with(h.list(&[t; 50]), EncodeOpts { compressed: true }).unwrap();
        assert_eq!(z[1], COMPRESSED);
        let back = decode(&z, &mut h2).unwrap();
        assert_eq!(heap::list_to_vec(back).unwrap().len(), 50);
    }

    #[test]
    fn known_otp_bytes() {
        // term_to_binary({ok, [1,2,3], <<"x">>, 1.5}) on OTP 29.
        let otp: [u8; 26] = [
            131, 104, 4, 119, 2, b'o', b'k', 107, 0, 3, 1, 2, 3, 109, 0, 0, 0, 1, b'x', 70, 0x3F,
            0xF8, 0, 0, 0, 0,
        ];
        let mut otp = otp.to_vec();
        otp.extend_from_slice(&[0, 0]);
        let mut h = Heap::new();
        let t = decode(&otp, &mut h).unwrap();
        assert_eq!(heap::format_term(t), "{ok,[1,2,3],<<\"x\">>,1.5}");
        assert_eq!(encode(t).unwrap(), otp);
    }
}
