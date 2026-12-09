//! OTP 29 External Term Format (version 131) encoder/decoder.
//!
//! Both encoding (`encode_term`) and decoding (`Decoder::term`) are strictly iterative
//! using explicit heap work stacks, so deeply nested structures (1,000,000+ levels) never
//! overflow the OS stack. All boxed term inspection uses the canonical runtime views
//! (`crate::term::boxed_view`, `crate::map`, `crate::binary`, `crate::record`, `crate::program`).

use super::zlib;
use crate::binary;
use crate::map;
use crate::nif::atom;
use crate::heap::TermAlloc;
use crate::nif::heap::{self, Heap, Term, TermHeap, NIL};
use crate::program;
use crate::record;
use crate::term::{self, BoxedView, Eterm};

pub const VERSION: u8 = 131;
pub const RECORD_EXT: u8 = 67;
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

/// Nesting limit for decoding untrusted input (iterative heap stack; bounded by input length).
pub const MAX_DEPTH: usize = 4_194_304;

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
// Encoding (strictly iterative)
// ---------------------------------------------------------------------------

/// Encoding options (`term_to_binary/2`).
#[derive(Debug, Clone, Copy, Default)]
pub struct EncodeOpts {
    /// `{compressed, Level}` — any non-zero level enables zlib compression.
    pub compressed: bool,
    /// `local` — wrap payload in `LOCAL_EXT` (`121`) with an instance-salted 32-bit checksum.
    pub local: bool,
}

fn local_ext_salt() -> u64 {
    static SALT: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *SALT.get_or_init(|| {
        let mut s = std::process::id() as u64 ^ 0x9E37_79B9_7F4A_7C15;
        let ptr = &SALT as *const _ as usize as u64;
        s ^= ptr.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        if let Ok(d) = crate::sys::clock::SystemTime::now().duration_since(crate::sys::clock::UNIX_EPOCH) {
            s ^= d.as_nanos() as u64;
        }
        // Final SplitMix64 avalanche.
        s = (s ^ (s >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        s = (s ^ (s >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        s ^ (s >> 31)
    })
}

/// Instance-salted 32-bit checksum for `LOCAL_EXT` (`<<131, 121, Hash:32, Body/binary>>`).
fn local_ext_hash(body: &[u8]) -> u32 {
    let mut h = local_ext_salt() ^ (body.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for &b in body {
        h ^= b as u64;
        h = h.wrapping_mul(0x1000_0000_01B3);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(0xFF51_AFD7_ED55_8CCD);
    h ^= h >> 33;
    (h ^ (h >> 32)) as u32
}

pub fn encode(t: Term) -> Result<Vec<u8>, EtfError> {
    encode_with(t, EncodeOpts::default())
}

pub fn encode_with(t: Term, opts: EncodeOpts) -> Result<Vec<u8>, EtfError> {
    let mut body = Vec::with_capacity(64);
    if opts.local {
        body.push(LOCAL_EXT);
        body.extend_from_slice(&[0u8; 4]);
        encode_term(t, &mut body)?;
        let hash = local_ext_hash(&body[5..]);
        body[1..5].copy_from_slice(&hash.to_be_bytes());
    } else {
        encode_term(t, &mut body)?;
    }
    if !opts.compressed {
        let mut out = Vec::with_capacity(body.len() + 1);
        out.push(VERSION);
        out.extend_from_slice(&body);
        return Ok(out);
    }
    let mut out = Vec::with_capacity(body.len() + 6);
    out.push(VERSION);
    let z = zlib::deflate(&body).map_err(|_| EtfError::BadCompressed)?;
    if z.len() + 5 < body.len() {
        out.push(COMPRESSED);
        out.extend_from_slice(&(body.len() as u32).to_be_bytes());
        out.extend_from_slice(&z);
        return Ok(out);
    }
    out.extend_from_slice(&body);
    Ok(out)
}

#[derive(Clone, Copy)]
enum EncodeOp {
    Term(Eterm),
    PatchFunSize { start: usize },
}

/// Appends the encoding of `t` without the version byte (dist payloads).
/// Strictly iterative on an explicit inline+overflow stack.
pub fn encode_term(t: Term, out: &mut Vec<u8>) -> Result<(), EtfError> {
    let mut stack = crate::term::InlineStack::<EncodeOp, 32>::default();
    stack.push(EncodeOp::Term(Eterm(t)));
    while let Some(op) = stack.pop() {
        let cur = match op {
            EncodeOp::Term(e) => e,
            EncodeOp::PatchFunSize { start } => {
                let size = (out.len() - start - 1) as u32;
                out[start + 1..start + 5].copy_from_slice(&size.to_be_bytes());
                continue;
            }
        };
        if let Some(v) = cur.as_small() {
            encode_int(v as i128, out);
            continue;
        }
        if cur.is_nil() {
            out.push(NIL_EXT);
            continue;
        }
        if cur.is_atom() {
            encode_atom(atom::name(cur.atom_id()).unwrap_or(""), out);
            continue;
        }
        if cur.is_local_pid() {
            let (node, creation) = local_node();
            let (i, s) = local_pid_parts(cur.pid_id());
            encode_pid(node, i, s, creation, out);
            continue;
        }
        if cur.is_local_port() {
            let (node, creation) = local_node();
            encode_port(node, cur.port_id(), creation, out);
            continue;
        }
        if cur.is_cons() {
            let mut items = Vec::new();
            let mut tail = cur;
            let mut bytes_ok = true;
            while tail.is_cons() {
                let h = tail.head();
                if !(h.is_small() && (0..=255).contains(&h.small_value())) {
                    bytes_ok = false;
                }
                items.push(h);
                tail = tail.tail();
            }
            if tail.is_nil() && bytes_ok && items.len() <= 65535 {
                out.push(STRING_EXT);
                out.extend_from_slice(&(items.len() as u16).to_be_bytes());
                out.extend(items.iter().map(|i| i.small_value() as u8));
            } else {
                out.push(LIST_EXT);
                out.extend_from_slice(&(items.len() as u32).to_be_bytes());
                stack.push(EncodeOp::Term(tail));
                for item in items.into_iter().rev() {
                    stack.push(EncodeOp::Term(item));
                }
            }
            continue;
        }
        if !cur.is_boxed() {
            return Err(EtfError::Unencodable(heap::format_term(cur.0)));
        }
        match term::boxed_view(cur) {
            BoxedView::Bignum { neg, limbs } => {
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
            BoxedView::Float(f) => {
                out.push(NEW_FLOAT_EXT);
                out.extend_from_slice(&f.to_bits().to_be_bytes());
            }
            BoxedView::Tuple(elems) => {
                if elems.len() <= 255 {
                    out.push(SMALL_TUPLE_EXT);
                    out.push(elems.len() as u8);
                } else {
                    out.push(LARGE_TUPLE_EXT);
                    out.extend_from_slice(&(elems.len() as u32).to_be_bytes());
                }
                for &x in elems.iter().rev() {
                    stack.push(EncodeOp::Term(x));
                }
            }
            BoxedView::Map => {
                let entries = map::sorted_entries(cur);
                out.push(MAP_EXT);
                out.extend_from_slice(&(entries.len() as u32).to_be_bytes());
                for (k, v) in entries.into_iter().rev() {
                    stack.push(EncodeOp::Term(v));
                    stack.push(EncodeOp::Term(k));
                }
            }
            BoxedView::Record => {
                let d = record::desc_of(cur);
                let n = record::field_count(cur);
                out.push(RECORD_EXT);
                out.extend_from_slice(&(n as u32).to_be_bytes());
                out.push(u8::from(d.exported));
                encode_atom(atom::name(d.module.atom_id()).unwrap_or(""), out);
                encode_atom(atom::name(d.name.atom_id()).unwrap_or(""), out);
                for &fld in &d.fields {
                    encode_atom(atom::name(fld.atom_id()).unwrap_or(""), out);
                }
                for i in (0..n).rev() {
                    stack.push(EncodeOp::Term(record::value(cur, i)));
                }
            }
            BoxedView::Bitstring => {
                let bits = binary::bit_size(cur) as usize;
                let nbytes = bits.div_ceil(8);
                if bits.is_multiple_of(8) {
                    out.push(BINARY_EXT);
                    out.extend_from_slice(&(nbytes as u32).to_be_bytes());
                    if let Some(s) = binary::as_bytes(cur) {
                        out.extend_from_slice(s);
                    } else {
                        let b = binary::to_bytes(cur);
                        out.extend_from_slice(&b);
                    }
                } else {
                    let b = binary::to_bytes(cur);
                    out.push(BIT_BINARY_EXT);
                    out.extend_from_slice(&(nbytes as u32).to_be_bytes());
                    let tail_bits = (bits % 8) as u8;
                    out.push(tail_bits);
                    out.extend_from_slice(&b[..nbytes - 1]);
                    out.push(b[nbytes - 1] & (0xFFu8 << (8 - tail_bits)));
                }
            }
            BoxedView::ExtPid {
                node,
                id,
                serial,
                creation,
            } => encode_pid(node.0, id, serial, creation, out),
            BoxedView::ExtPort { node, id, creation } => encode_port(node.0, id, creation, out),
            BoxedView::LocalRef => {
                let (node, creation) = local_node();
                let (words, len) = term::local_ref_words(cur);
                encode_ref(node, creation, &words[..len], out);
            }
            BoxedView::ExtRef {
                node,
                creation,
                words,
                len,
            } => encode_ref(node.0, creation, &words[..len], out),
            BoxedView::Resource(r) => {
                // Resources travel as magic references; local round-trips recover the resource.
                let (node, creation) = local_node();
                let id = unsafe {
                    crate::nif::resource::serial_id(r as *mut crate::nif::resource::ResourceHdr)
                };
                encode_ref(
                    node,
                    creation,
                    &[id as u32, (id >> 32) as u32, 0xFFFF_FFFF],
                    out,
                );
            }
            BoxedView::Export {
                module,
                function,
                arity,
            } => {
                out.push(EXPORT_EXT);
                encode_atom(atom::name(module.atom_id()).unwrap_or(""), out);
                encode_atom(atom::name(function.atom_id()).unwrap_or(""), out);
                out.push(SMALL_INTEGER_EXT);
                out.push(arity);
            }
            BoxedView::Fun { entry, free } => {
                let start = out.len();
                let uniq = program::register_fun_entry(entry);
                out.push(NEW_FUN_EXT);
                out.extend_from_slice(&[0; 4]); // patched by PatchFunSize
                out.push(entry.arity as u8);
                out.extend_from_slice(&uniq);
                out.extend_from_slice(&entry.index.to_be_bytes());
                out.extend_from_slice(&(free.len() as u32).to_be_bytes());
                // Module, OldIndex, OldUniq, Pid:
                encode_atom(atom::name(Eterm(entry.module).atom_id()).unwrap_or(""), out);
                encode_int(entry.index as i128, out);
                encode_int(entry.uniq as i128, out);
                let (node, creation) = local_node();
                encode_pid(node, 0, 0, creation, out);
                stack.push(EncodeOp::PatchFunSize { start });
                for &fv in free.iter().rev() {
                    stack.push(EncodeOp::Term(fv));
                }
            }
            BoxedView::Unknown(_) => {
                return Err(EtfError::Unencodable(heap::format_term(cur.0)))
            }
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

// ---------------------------------------------------------------------------
// Decoding (strictly iterative)
// ---------------------------------------------------------------------------

enum DecodeFrame {
    Tuple {
        elems: Vec<Term>,
        remaining: usize,
    },
    List {
        elems: Vec<Term>,
        remaining: usize,
    },
    Map {
        pairs: Vec<(Term, Term)>,
        pending_key: Option<Term>,
        remaining_pairs: usize,
    },
    Record {
        module: Term,
        name: Term,
        exported: bool,
        fields: Vec<Term>,
        values: Vec<Term>,
        remaining: usize,
    },
    Fun {
        start: usize,
        size: usize,
        arity: u8,
        uniq: [u8; 16],
        index: u32,
        module: Term,
        /// Receives `[old_index, old_uniq, pid, free0..free(nfree-1)]`.
        items: Vec<Term>,
        remaining: usize,
    },
}

/// Decoding context. Erases the backing allocator behind `&mut dyn TermAlloc` so `Decoder`
/// and its term constructors are monomorphized only once across `HeapArena` and `Process`.
pub struct Decoder<'a, 'h> {
    pub data: &'a [u8],
    pub pos: usize,
    pub heap: TermHeap<&'h mut dyn TermAlloc>,
    /// `binary_to_term(B, [safe])`: refuse to create new atoms.
    pub safe: bool,
    /// Atom cache from a distribution header (`ATOM_CACHE_REF`).
    pub atom_cache: Option<&'a [Term]>,
}

impl<'a, 'h> Decoder<'a, 'h> {
    pub fn new(data: &'a [u8], heap: &'h mut TermHeap<impl TermAlloc>) -> Self {
        Decoder {
            data,
            pos: 0,
            heap: TermHeap::from_alloc(&mut heap.allocator as &mut dyn TermAlloc),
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
        if utf8 {
            let text = core::str::from_utf8(raw).map_err(|_| EtfError::BadAtom)?;
            self.make_atom(text)
        } else {
            let text = atom::latin1_to_string(raw);
            self.make_atom(&text)
        }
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

    fn decode_export_arity(&mut self) -> Result<u8, EtfError> {
        let tag = self.u8()?;
        let v = match tag {
            SMALL_INTEGER_EXT => self.u8()? as i64,
            INTEGER_EXT => self.u32()? as i32 as i64,
            _ => return Err(EtfError::BadTag(EXPORT_EXT)),
        };
        if !(0..=255).contains(&v) {
            return Err(EtfError::BadTag(EXPORT_EXT));
        }
        Ok(v as u8)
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
                    // `heap.resource` retains its own reference; release the temporary handle.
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

    /// Decodes one term (no version byte). Strictly iterative on an explicit heap stack.
    pub fn term(&mut self, base_depth: usize) -> Result<Term, EtfError> {
        let mut frames: Vec<DecodeFrame> = Vec::new();
        loop {
            if base_depth + frames.len() > MAX_DEPTH {
                return Err(EtfError::TooDeep);
            }
            let tag = self.u8()?;
            let mut val: Term = match tag {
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
                    if !f.is_finite() {
                        return Err(EtfError::BadTag(tag));
                    }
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
                    if !f.is_finite() {
                        return Err(EtfError::BadTag(tag));
                    }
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
                NIL_EXT => NIL,
                STRING_EXT => {
                    let n = self.u16()? as usize;
                    let raw = self.take(n)?;
                    self.heap.string(raw)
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
                            self.heap.binary(&[])
                        } else {
                            return Err(EtfError::BadTag(tag));
                        }
                    } else {
                        let raw = self.take(n)?;
                        self.heap.bitstring(raw, (n as u64 - 1) * 8 + bits as u64)
                    }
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
                    let a = self.decode_export_arity()?;
                    self.heap.export(m, f, a)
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
                    if n > crate::bif::MAX_TUPLE_ARITY {
                        return Err(EtfError::BadTag(tag));
                    }
                    if n == 0 {
                        self.heap.tuple(&[])
                    } else {
                        frames.push(DecodeFrame::Tuple {
                            elems: Vec::with_capacity(n),
                            remaining: n,
                        });
                        continue;
                    }
                }
                LIST_EXT => {
                    let n = self.u32()? as usize;
                    if n > self.data.len() - self.pos {
                        return Err(EtfError::Truncated);
                    }
                    frames.push(DecodeFrame::List {
                        elems: Vec::with_capacity(n),
                        remaining: n,
                    });
                    continue;
                }
                MAP_EXT => {
                    let n = self.u32()? as usize;
                    if n > (self.data.len() - self.pos) / 2 {
                        return Err(EtfError::Truncated);
                    }
                    if n == 0 {
                        self.heap.map_sorted(&[])
                    } else {
                        frames.push(DecodeFrame::Map {
                            pairs: Vec::with_capacity(n),
                            pending_key: None,
                            remaining_pairs: n,
                        });
                        continue;
                    }
                }
                RECORD_EXT => {
                    let n = self.u32()? as usize;
                    if n > (self.data.len() - self.pos) / 2 {
                        return Err(EtfError::Truncated);
                    }
                    let flags = self.u8()?;
                    let exported = (flags & 1) != 0;
                    let module = self.atom()?;
                    let name = self.atom()?;
                    let mut fields = Vec::with_capacity(n);
                    for _ in 0..n {
                        fields.push(self.atom()?);
                    }
                    if n == 0 {
                        self.heap.native_record(module, name, exported, &[], &[])
                    } else {
                        frames.push(DecodeFrame::Record {
                            module,
                            name,
                            exported,
                            fields,
                            values: Vec::with_capacity(n),
                            remaining: n,
                        });
                        continue;
                    }
                }
                NEW_FUN_EXT => {
                    let size = self.u32()? as usize;
                    let start = self.pos;
                    let arity = self.u8()?;
                    let uniq: [u8; 16] = self.take(16)?.try_into().expect("16");
                    let index = self.u32()?;
                    let nfree = self.u32()? as usize;
                    let module = self.atom()?;
                    if nfree > self.data.len() - self.pos {
                        return Err(EtfError::Truncated);
                    }
                    // Decode `old_index`, `old_uniq`, `pid`, then `nfree` free vars.
                    let total = nfree.checked_add(3).ok_or(EtfError::Truncated)?;
                    frames.push(DecodeFrame::Fun {
                        start,
                        size,
                        arity,
                        uniq,
                        index,
                        module,
                        items: Vec::with_capacity(total),
                        remaining: total,
                    });
                    continue;
                }
                other => return Err(EtfError::BadTag(other)),
            };

            // Deliver `val` to the top pending frame, unwinding completed frames iteratively.
            loop {
                let Some(top) = frames.last_mut() else {
                    return Ok(val);
                };
                match top {
                    DecodeFrame::Tuple { elems, remaining } => {
                        elems.push(val);
                        *remaining -= 1;
                        if *remaining > 0 {
                            break;
                        }
                        let Some(DecodeFrame::Tuple { elems, .. }) = frames.pop() else {
                            unreachable!()
                        };
                        val = self.heap.tuple(&elems);
                    }
                    DecodeFrame::List { elems, remaining } => {
                        if *remaining > 0 {
                            elems.push(val);
                            *remaining -= 1;
                            break;
                        }
                        // All elements collected; `val` is the tail.
                        let Some(DecodeFrame::List { elems, .. }) = frames.pop() else {
                            unreachable!()
                        };
                        val = self.heap.list_with_tail(&elems, val);
                    }
                    DecodeFrame::Map {
                        pairs,
                        pending_key,
                        remaining_pairs,
                    } => {
                        if let Some(k) = pending_key.take() {
                            pairs.push((k, val));
                            *remaining_pairs -= 1;
                            if *remaining_pairs > 0 {
                                break;
                            }
                            let Some(DecodeFrame::Map { pairs, .. }) = frames.pop() else {
                                unreachable!()
                            };
                            val = self.heap.map(&pairs, false).ok_or(EtfError::BadTag(MAP_EXT))?;
                        } else {
                            *pending_key = Some(val);
                            break;
                        }
                    }
                    DecodeFrame::Record { values, remaining, .. } => {
                        values.push(val);
                        *remaining -= 1;
                        if *remaining > 0 {
                            break;
                        }
                        let Some(DecodeFrame::Record {
                            module,
                            name,
                            exported,
                            fields,
                            values,
                            ..
                        }) = frames.pop()
                        else {
                            unreachable!()
                        };
                        val = self
                            .heap
                            .native_record(module, name, exported, &fields, &values);
                    }
                    DecodeFrame::Fun { items, remaining, .. } => {
                        items.push(val);
                        *remaining -= 1;
                        if *remaining > 0 {
                            break;
                        }
                        let Some(DecodeFrame::Fun {
                            start,
                            size,
                            arity,
                            uniq,
                            index,
                            module,
                            items,
                            ..
                        }) = frames.pop()
                        else {
                            unreachable!()
                        };
                        // OTP ETF spec: `Size` includes the 4-byte Size field itself; `start`
                        // is right after reading `Size`, so `self.pos - start + 4 == size`.
                        if self.pos - start + 4 != size {
                            return Err(EtfError::BadTag(NEW_FUN_EXT));
                        }
                        val = self.heap.fun(
                            arity,
                            uniq,
                            index,
                            module,
                            items[0],
                            items[1],
                            items[2],
                            &items[3..],
                        );
                    }
                }
            }
        }
    }
}

fn decode_top(d: &mut Decoder<'_, '_>) -> Result<Term, EtfError> {
    if d.data.get(d.pos) == Some(&LOCAL_EXT) {
        d.pos += 1;
        let expected_hash = d.u32()?;
        let body_start = d.pos;
        let t = d.term(0)?;
        if local_ext_hash(&d.data[body_start..d.pos]) != expected_hash {
            return Err(EtfError::BadTag(LOCAL_EXT));
        }
        return Ok(t);
    }
    d.term(0)
}

/// `binary_to_term/1,2` returning the term and the number of bytes consumed.
pub fn decode_prefix(data: &[u8], h: &mut TermHeap<impl TermAlloc>, safe: bool) -> Result<(Term, usize), EtfError> {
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
        let t = decode_top(&mut d)?;
        if d.pos != raw.len() {
            return Err(EtfError::Trailing);
        }
        return Ok((t, data.len()));
    }
    let mut d = Decoder::new(data, h);
    d.safe = safe;
    d.pos = 1;
    let t = decode_top(&mut d)?;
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
        let rec = h.native_record(
            heap::mk_atom("rec_mod"),
            heap::mk_atom("pt"),
            false,
            &[heap::mk_atom("x"), heap::mk_atom("y")],
            &[heap::small(10), heap::small(20)],
        );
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
            rec,
            NIL,
            heap::mk_atom("é"),
        ]);
        let enc = encode(t).unwrap();
        let mut h2 = Heap::new();
        let back = decode(&enc, &mut h2).unwrap();
        assert_eq!(heap::format_term(back), heap::format_term(t));
        assert!(heap::eq_exact(back, t));
        let z = encode_with(
            h.list(&[t; 50]),
            EncodeOpts {
                compressed: true,
                ..Default::default()
            },
        )
        .unwrap();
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

    #[test]
    fn known_otp29_native_record_bytes() {
        // Real OTP 29 term_to_binary(#rec_etf_test:pt{x = 10, y = 20})
        let otp: &[u8] = &[
            131, 67, 0, 0, 0, 2, 0, 119, 12, b'r', b'e', b'c', b'_', b'e', b't', b'f', b'_', b't',
            b'e', b's', b't', 119, 2, b'p', b't', 119, 1, b'x', 119, 1, b'y', 97, 10, 97, 20,
        ];
        let mut h = Heap::new();
        let t = decode(otp, &mut h).unwrap();
        assert_eq!(heap::format_term(t), "#rec_etf_test:pt{x = 10,y = 20}");
        assert_eq!(encode(t).unwrap(), otp);
    }

    #[test]
    fn rejects_large_tuple_above_max_arity() {
        let count = crate::bif::MAX_TUPLE_ARITY + 1;
        let over = (count as u32).to_be_bytes();
        let mut bytes = Vec::with_capacity(6 + count);
        bytes.extend_from_slice(&[VERSION, LARGE_TUPLE_EXT, over[0], over[1], over[2], over[3]]);
        bytes.resize(6 + count, NIL_EXT);
        let mut h = Heap::new();
        assert_eq!(decode(&bytes, &mut h), Err(EtfError::BadTag(LARGE_TUPLE_EXT)));
    }

    #[test]
    fn local_ext_roundtrip_compressed_used_and_checksum_validation() {
        let mut h = Heap::new();
        let tuple = h.tuple(&[heap::small(1), heap::small(0), heap::small(86400)]);
        let plain = encode(tuple).unwrap();
        let local = encode_with(
            tuple,
            EncodeOpts {
                compressed: false,
                local: true,
            },
        )
        .unwrap();
        // OTP 29 LOCAL_EXT format: <<131, 121, Hash:32, Body/binary>>.
        assert_eq!(local[0], VERSION);
        assert_eq!(local[1], LOCAL_EXT);
        assert_eq!(local.len(), plain.len() + 5);
        assert_eq!(&local[6..], &plain[1..]);

        // Roundtrip with normal decode, safe decode, and trailing bytes (`used`).
        let mut h2 = Heap::new();
        let dec = decode(&local, &mut h2).unwrap();
        assert_eq!(heap::format_term(dec), "{1,0,86400}");
        let mut with_tail = local.clone();
        with_tail.extend_from_slice(&[99, 100]);
        let (dec_used, used) = decode_prefix(&with_tail, &mut h2, true).unwrap();
        assert_eq!(heap::format_term(dec_used), "{1,0,86400}");
        assert_eq!(used, local.len());

        // Corrupted checksum or payload byte must fail.
        let mut bad_hash = local.clone();
        bad_hash[2] ^= 1;
        assert_eq!(decode(&bad_hash, &mut h2), Err(EtfError::BadTag(LOCAL_EXT)));
        let mut bad_body = local.clone();
        *bad_body.last_mut().unwrap() ^= 1;
        assert_eq!(decode(&bad_body, &mut h2), Err(EtfError::BadTag(LOCAL_EXT)));

        // Compressed + local wraps LOCAL_EXT inside COMPRESSED, matching OTP 29.
        let elem = h.binary(b"hello_world");
        let elems = vec![elem; 200];
        let big = h.list_with_tail(&elems, NIL);
        let local_comp = encode_with(
            big,
            EncodeOpts {
                compressed: true,
                local: true,
            },
        )
        .unwrap();
        assert_eq!(local_comp[0], VERSION);
        assert_eq!(local_comp[1], COMPRESSED);
        let dec_comp = decode(&local_comp, &mut h2).unwrap();
        assert_eq!(encode(dec_comp).unwrap(), encode(big).unwrap());
    }
}
