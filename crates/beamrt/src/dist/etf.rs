//! OTP 29 External Term Format (version 131) encoder/decoder.
//!
//! Both encoding (`encode_term`) and decoding (`Decoder::term`) are strictly iterative
//! using explicit heap work stacks, so deeply nested structures (1,000,000+ levels) never
//! overflow the OS stack. All boxed term inspection uses the canonical runtime views
//! (`crate::term::boxed_view`, `crate::map`, `crate::binary`, `crate::record`, `crate::program`).

use super::zlib;
use crate::binary;
use crate::keyed::Sorting;
use crate::map;
use crate::pieces::{Row, Run, Runs};
use crate::nif::atom;
use crate::heap::TermAlloc;
use crate::nif::heap::{self, Heap, Term, TermHeap, NIL};
use crate::program;
use crate::record;
use crate::scope;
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
    /// An output chunk's size is beyond what a `Vec` can hold (`term_to_binary` raises
    /// `system_limit`).
    SystemLimit,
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
    /// `{minor_version, 0 | 1}` (OTP 29.1.2's default is 2): below 2, atoms that latin1 can
    /// hold are `ATOM_EXT`; at 0, floats are the text `FLOAT_EXT`.
    pub legacy_minor: Option<u8>,
}

fn local_ext_salt() -> u64 {
    static SALT: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *SALT.get_or_init(|| {
        let mut s = crate::sys::process_id() as u64 ^ 0x9E37_79B9_7F4A_7C15;
        let ptr = &SALT as *const _ as usize as u64;
        s ^= ptr.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        s ^= crate::sys::clock::system_time_ns() as u64;
        // Final SplitMix64 avalanche.
        s = (s ^ (s >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        s = (s ^ (s >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        s ^ (s >> 31)
    })
}

/// Instance-salted 32-bit checksum for `LOCAL_EXT`.
struct LocalHash {
    hash: u64,
    offset: usize,
}

impl LocalHash {
    fn new(len: usize) -> Self {
        Self {
            hash: local_ext_salt() ^ (len as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15),
            offset: 0,
        }
    }

    fn step(&mut self, body: &[u8]) -> bool {
        let end = (self.offset + 2048).min(body.len());
        for &byte in &body[self.offset..end] {
            self.hash ^= u64::from(byte);
            self.hash = self.hash.wrapping_mul(0x1000_0000_01B3);
        }
        self.offset = end;
        end == body.len()
    }

    fn finish(self) -> u32 {
        let mut h = self.hash;
        h ^= h >> 33;
        h = h.wrapping_mul(0xFF51_AFD7_ED55_8CCD);
        h ^= h >> 33;
        (h ^ (h >> 32)) as u32
    }
}

pub fn encode(t: Term) -> Result<Vec<u8>, EtfError> {
    encode_with(t, EncodeOpts::default())
}

pub fn encode_with(t: Term, opts: EncodeOpts) -> Result<Vec<u8>, EtfError> {
    let mut job = EncodeJob::new(t, opts);
    while !job.step(AT_ONCE)?.1 {}
    Ok(job.finish())
}

/// So many units, a reduction each, are done in one go by whoever cannot stop and come back.
const AT_ONCE: usize = 64;

/// Tells the scope that a reduction went into large keys, without an end.
fn went_on() -> Result<(), EtfError> {
    if scope::pass(scope::WORDS_PER_RED) { Ok(()) } else { Err(EtfError::SystemLimit) }
}

/// The most one unit of [`EncodeState::step`] writes: an atom (up to 255 characters of
/// 4 bytes) and a pid with a node atom (a fun header), or 256 bytes of a binary or bignum.
const UNIT_BYTES: usize = 4096;

pub(crate) struct EncodeJob {
    cursor: EncodeState,
    /// The encoding while terms are written, in chunks once large (`bulk::OutBuf`).
    out: crate::bulk::OutBuf,
    /// The joined encoding, for the local hash, compression and the result.
    body: Vec<u8>,
    stage: EncodeStage,
    compressed: bool,
    local: bool,
}

enum EncodeStage {
    Terms,
    Join,
    Local(LocalHash),
    Compress(zlib::Deflater),
    Done,
}

impl EncodeJob {
    pub(crate) fn new(term: Term, opts: EncodeOpts) -> Self {
        let mut body = Vec::with_capacity(64);
        body.push(VERSION);
        if opts.local {
            body.extend_from_slice(&[LOCAL_EXT, 0, 0, 0, 0]);
        }
        Self {
            cursor: EncodeState::with_minor(term, opts.legacy_minor),
            out: crate::bulk::OutBuf::new(body),
            body: Vec::new(),
            stage: EncodeStage::Terms,
            compressed: opts.compressed,
            local: opts.local,
        }
    }

    /// What was done, which can be more than `budget`: a unit is finished once it is begun.
    pub(crate) fn step(&mut self, mut budget: usize) -> Result<(usize, bool), EtfError> {
        let initial = budget;
        let mut over = 0;
        let mut spend = |budget: &mut usize, used: usize| {
            over += used.saturating_sub(*budget);
            *budget = budget.saturating_sub(used);
        };
        while budget != 0 {
            match &mut self.stage {
                EncodeStage::Terms => {
                    let (used, done) = self.cursor.write_terms::<false>(&mut self.out, budget)?;
                    spend(&mut budget, used);
                    if done {
                        self.stage = EncodeStage::Join;
                    }
                }
                EncodeStage::Join => {
                    if let Some(body) =
                        self.out.join(&mut budget).map_err(|_| EtfError::SystemLimit)?
                    {
                        self.body = body;
                        self.stage = if self.local {
                            EncodeStage::Local(LocalHash::new(self.body.len() - 6))
                        } else {
                            self.after_hash()
                        };
                    }
                }
                EncodeStage::Local(hash) => {
                    budget -= 1;
                    if hash.step(&self.body[6..]) {
                        let EncodeStage::Local(hash) =
                            core::mem::replace(&mut self.stage, EncodeStage::Done)
                        else {
                            unreachable!();
                        };
                        self.body[2..6].copy_from_slice(&hash.finish().to_be_bytes());
                        self.stage = self.after_hash();
                    }
                }
                EncodeStage::Compress(stream) => {
                    spend(&mut budget, 32);
                    if stream
                        .step(&self.body[1..])
                        .map_err(|_| EtfError::BadCompressed)?
                    {
                        let EncodeStage::Compress(stream) =
                            core::mem::replace(&mut self.stage, EncodeStage::Done)
                        else {
                            unreachable!();
                        };
                        let compressed = stream.finish();
                        if compressed.len() < self.body.len() {
                            self.body = compressed;
                        }
                    }
                }
                EncodeStage::Done => return Ok((initial - budget + over, true)),
            }
        }
        Ok((initial + over, false))
    }

    fn after_hash(&self) -> EncodeStage {
        if self.compressed {
            let mut header = [VERSION, COMPRESSED, 0, 0, 0, 0];
            header[2..].copy_from_slice(&((self.body.len() - 1) as u32).to_be_bytes());
            EncodeStage::Compress(zlib::Deflater::new(&header))
        } else {
            EncodeStage::Done
        }
    }

    pub(crate) fn finish(self) -> Vec<u8> {
        self.body
    }
}

/// An encoding going from one scope to another. Large joined outputs use a heap
/// block so that the sender can relinquish a mapped output in steps.
pub(crate) struct ScopeEncode {
    cursor: EncodeState,
    out: crate::bulk::OutBuf,
    terms_done: bool,
    work_due: usize,
    join: Option<ScopeJoin>,
}

struct ScopeJoin {
    block: crate::heap::Block,
    position: crate::bulk::JoinPosition,
    written: usize,
}

pub(crate) enum ScopeBytes {
    Small(Vec<u8>),
    Large { block: crate::heap::Block, len: usize },
}

impl ScopeBytes {
    pub(crate) fn as_slice(&self) -> &[u8] {
        match self {
            Self::Small(bytes) => bytes,
            Self::Large { block, len } => {
                // SAFETY: a joined encoding exposes only the bytes written by the encoder.
                unsafe { core::slice::from_raw_parts(block.start().cast(), *len) }
            }
        }
    }

    pub(crate) fn discard_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        if *budget == 0 {
            return false;
        }
        match self {
            Self::Small(bytes) => {
                *budget = budget.saturating_sub(1 + bytes.capacity() / bytes_per_work);
                *bytes = Vec::new();
                true
            }
            Self::Large { block, len } => {
                // There is no reader after reclamation begins.
                *len = 0;
                let returned = block.release_step(budget.saturating_mul(bytes_per_work));
                *budget = budget.saturating_sub(1 + returned.bytes / bytes_per_work);
                returned.done
            }
        }
    }
}

impl ScopeEncode {
    pub(crate) fn new(term: Eterm, report: Option<usize>) -> Self {
        Self {
            cursor: EncodeState::crossing(term.0, report),
            out: crate::bulk::OutBuf::new(Vec::with_capacity(64)),
            terms_done: false,
            work_due: 0,
            join: None,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.out.len()
    }

    pub(crate) fn step(&mut self, budget: &mut usize) -> Result<Option<ScopeBytes>, EtfError> {
        self.work_due = crate::bulk::debit_work(budget, self.work_due);
        while !self.terms_done && *budget != 0 {
            let (used, done) = self.cursor.write_terms::<true>(&mut self.out, *budget)?;
            self.work_due = crate::bulk::debit_work(budget, used);
            self.terms_done = done;
        }
        if *budget == 0 {
            return Ok(None);
        }
        if let Some(bytes) = self.out.take_small() {
            return Ok(Some(ScopeBytes::Small(bytes)));
        }
        if self.join.is_none() {
            let words = self.out.len().div_ceil(size_of::<u64>());
            let block = crate::heap::Block::try_new(words).ok_or(EtfError::SystemLimit)?;
            self.join = Some(ScopeJoin { block, position: Default::default(), written: 0 });
        }
        let join = self.join.as_mut().expect("joining a large encoding");
        let done = self.out.drain_join(&mut join.position, budget, |src| {
            // SAFETY: the block has room for all the encoded bytes, and the input
            // chunks are owned by a separate allocation.
            unsafe {
                core::ptr::copy_nonoverlapping(src.as_ptr(), join.block.start().cast::<u8>().add(join.written), src.len());
            }
            join.written += src.len();
        });
        Ok(done.then(|| {
            let join = self.join.take().unwrap();
            ScopeBytes::Large { block: join.block, len: join.written }
        }))
    }

    pub(crate) fn discard_step(&mut self, budget: &mut usize, bytes_per_work: usize) -> bool {
        if !self.out.discard_step(budget, bytes_per_work) {
            return false;
        }
        if let Some(join) = &mut self.join {
            if *budget == 0 {
                return false;
            }
            let returned = join.block.release_step(budget.saturating_mul(bytes_per_work));
            *budget = budget.saturating_sub(1 + returned.bytes / bytes_per_work);
            if !returned.done {
                return false;
            }
            self.join = None;
        }
        true
    }
}

#[derive(Clone, Copy)]
enum EncodeOp {
    Term(Eterm),
    Terms(&'static [Eterm]),
    ListScan {
        start: Eterm,
        cur: Eterm,
        len: u32,
        bytes: bool,
    },
    ListItems {
        cur: Eterm,
        string: bool,
    },
    RecordFields {
        record: Eterm,
        index: usize,
    },
    RecordValues {
        record: Eterm,
        index: usize,
    },
    Bitstring {
        term: Eterm,
        offset: u64,
        bits: u64,
    },
    Bignum {
        limbs: &'static [u64],
        offset: usize,
        bytes: usize,
    },
    Map,
    StandIn,
    PatchFunSize {
        start: usize,
    },
}

/// The entries of a map, which are encoded in the exact order of their keys. (There is nothing to be given back for
/// each: maps can be within each other to any depth.)
enum MapEncode {
    InOrder { keys: &'static [u64], values: &'static [u64], next: usize },
    /// Among [`EncodeState::sorted`].
    Sorted(Run, usize),
}

/// A map whose entries are being put in order.
struct Ordering {
    entries: map::Entries,
    sorting: Sorting,
}

struct StandIn {
    text: term::Printer,
    written: Option<usize>,
}

pub(crate) struct EncodeState {
    stack: crate::term::InlineStack<EncodeOp, 32>,
    maps: Row<MapEncode>,
    sorted: Runs<(Eterm, Eterm)>,
    /// The map that comes next, unless its entries are in order.
    ordering: Option<Box<Ordering>>,
    /// `PatchFunSize` ops on the stack.
    patches: usize,
    /// `term_to_binary`'s `{minor_version, 0 | 1}`; `None` is the default, 2.
    legacy_minor: Option<u8>,
    /// Of a term for another scope: put text in place of what must stay in this one, instead of
    /// refusing it.
    report: Option<usize>,
    stand_in: Option<Box<StandIn>>,
}

impl EncodeState {
    /// Funs, ports and handles of the runtime's objects stay in their scope. Reports can
    /// describe them within the report size limit.
    fn crossing(term: Term, report: Option<usize>) -> Self {
        Self { report, ..Self::new(term) }
    }

    fn stand_in(&mut self, term: Eterm, out: &mut Vec<u8>) -> Result<(), EtfError> {
        if self.report.is_none() {
            // The caller only needs the refusal. Formatting a forbidden term could itself
            // take longer than all the permitted encoding work.
            return Err(EtfError::Unencodable(String::new()));
        }
        if term.is_atom() {
            let text = atom::name(term.atom_id()).unwrap_or("");
            out.push(BINARY_EXT);
            out.extend_from_slice(&(text.len() as u32).to_be_bytes());
            out.extend_from_slice(text.as_bytes());
        } else {
            self.stand_in = Some(Box::new(StandIn {
                text: term::Printer::new(term, term::Style::Plain, None),
                written: None,
            }));
            self.stack.push(EncodeOp::StandIn);
        }
        Ok(())
    }

    pub(crate) fn new(term: Term) -> Self {
        Self::with_minor(term, None)
    }

    pub(crate) fn with_minor(term: Term, legacy_minor: Option<u8>) -> Self {
        let mut stack = crate::term::InlineStack::default();
        stack.push(EncodeOp::Term(Eterm(term)));
        Self {
            stack,
            maps: Row::new(),
            sorted: Runs::new(),
            ordering: None,
            patches: 0,
            legacy_minor,
            report: None,
            stand_in: None,
        }
    }

    #[inline]
    fn write_terms<const CROSSING: bool>(
        &mut self, out: &mut crate::bulk::OutBuf, budget: usize,
    ) -> Result<(usize, bool), EtfError> {
        // One unit writes at most UNIT_BYTES. Keep a local fun's environment in
        // the current chunk until the encoder has filled in its ETF size field.
        let units = if self.patches == 0 {
            out.tail(UNIT_BYTES).map_err(|_| EtfError::SystemLimit)?;
            budget.min((out.room() / UNIT_BYTES).max(1))
        } else {
            budget
        };
        self.run::<CROSSING>(units, out.head())
    }

    pub(crate) fn step(&mut self, budget: usize, out: &mut Vec<u8>) -> Result<(usize, bool), EtfError> {
        self.run::<false>(budget, out)
    }

    /// [`EncodeState::step`]; `CROSSING` for a term made with [`EncodeState::crossing`].
    pub(crate) fn run<const CROSSING: bool>(
        &mut self,
        budget: usize,
        out: &mut Vec<u8>,
    ) -> Result<(usize, bool), EtfError> {
        let latin1 = self.legacy_minor.is_some();
        let float_text = self.legacy_minor == Some(0);
        let mut work = 0;
        while work < budget {
            let stack = &mut self.stack;
            let Some(op) = stack.pop() else {
                return Ok((work, true));
            };
            work += 1;
            let cur = match op {
                EncodeOp::Term(e) => e,
                EncodeOp::Terms(terms) => {
                    if let Some((&first, rest)) = terms.split_first() {
                        if !rest.is_empty() {
                            stack.push(EncodeOp::Terms(rest));
                        }
                        stack.push(EncodeOp::Term(first));
                    }
                    continue;
                }
                EncodeOp::ListScan {
                    start,
                    cur,
                    len,
                    bytes,
                } => {
                    if cur.is_cons() {
                        let head = cur.head();
                        stack.push(EncodeOp::ListScan {
                            start,
                            cur: cur.tail(),
                            len: len.checked_add(1).ok_or(EtfError::TooDeep)?,
                            bytes: bytes
                                && head
                                    .as_small()
                                    .is_some_and(|value| (0..=255).contains(&value)),
                        });
                    } else {
                        let string = cur.is_nil() && bytes && len <= u16::MAX.into();
                        if string {
                            out.push(STRING_EXT);
                            out.extend_from_slice(&(len as u16).to_be_bytes());
                        } else {
                            out.push(LIST_EXT);
                            out.extend_from_slice(&len.to_be_bytes());
                        }
                        stack.push(EncodeOp::ListItems { cur: start, string });
                    }
                    continue;
                }
                EncodeOp::ListItems { cur, string } => {
                    if cur.is_cons() {
                        stack.push(EncodeOp::ListItems {
                            cur: cur.tail(),
                            string,
                        });
                        if string {
                            out.push(cur.head().small_value() as u8);
                        } else {
                            stack.push(EncodeOp::Term(cur.head()));
                        }
                    } else if !string {
                        stack.push(EncodeOp::Term(cur));
                    }
                    continue;
                }
                EncodeOp::RecordFields {
                    record: value,
                    index,
                } => {
                    if index < record::field_count(value) {
                        let field = record::field(value, index);
                        encode_atom_as(atom::name(field.atom_id()).unwrap_or(""), latin1, out);
                        stack.push(EncodeOp::RecordFields {
                            record: value,
                            index: index + 1,
                        });
                    }
                    continue;
                }
                EncodeOp::RecordValues {
                    record: value,
                    index,
                } => {
                    if index < record::field_count(value) {
                        stack.push(EncodeOp::RecordValues {
                            record: value,
                            index: index + 1,
                        });
                        stack.push(EncodeOp::Term(record::value(value, index)));
                    }
                    continue;
                }
                EncodeOp::Bitstring { term, offset, bits } => {
                    let end = (offset + 2048).min(bits);
                    let (base, start, _) = binary::parts(term);
                    if let Some(bytes) = binary::as_bytes(term) {
                        out.extend_from_slice(&bytes[(offset / 8) as usize..(end / 8) as usize]);
                    } else {
                        let mut i = offset;
                        while i < end {
                            let n = (end - i).min(8) as u32;
                            let value = binary::read_bits(base, start + i, n) as u8;
                            out.push(value << (8 - n));
                            i += u64::from(n);
                        }
                    }
                    if end < bits {
                        stack.push(EncodeOp::Bitstring {
                            term,
                            offset: end,
                            bits,
                        });
                    }
                    continue;
                }
                EncodeOp::Bignum {
                    limbs,
                    offset,
                    bytes,
                } => {
                    let end = (offset + 256).min(bytes);
                    for i in (offset..end).step_by(8) {
                        out.extend_from_slice(&limbs[i / 8].to_le_bytes()[..(end - i).min(8)]);
                    }
                    if end < bytes {
                        stack.push(EncodeOp::Bignum {
                            limbs,
                            offset: end,
                            bytes,
                        });
                    }
                    continue;
                }
                EncodeOp::Map => {
                    if let Some(ordering) = &mut self.ordering {
                        stack.push(EncodeOp::Map);
                        let Ordering { entries, sorting } = &mut **ordering;
                        // As much as another unit is worth, or what it takes at least.
                        let mut few = scope::Paced::new(scope::WORDS_PER_RED);
                        while few.more() {
                            if let Some((key, value)) = entries.next() {
                                sorting.push(&mut self.sorted, (key, value));
                                few.words(4);
                                continue;
                            }
                            match sorting.step(&mut self.sorted, &mut few) {
                                Some(false) => {}
                                Some(true) => {
                                    if let Some(ordering) = self.ordering.take() {
                                        self.maps.push(MapEncode::Sorted(ordering.sorting.finish(&mut self.sorted), 0));
                                    }
                                    break;
                                }
                                None => went_on()?,
                            }
                        }
                        work += few.gone().div_ceil(scope::WORDS_PER_RED).saturating_sub(1);
                        continue;
                    }
                    let last = self.maps.len() - 1;
                    let next = match &mut self.maps[last] {
                        MapEncode::InOrder { keys, values, next } => {
                            *next += 1;
                            keys.get(*next - 1).map(|&key| (Eterm(key), Eterm(values[*next - 1])))
                        }
                        MapEncode::Sorted(run, next) => {
                            *next += 1;
                            self.sorted.of(run).get(*next - 1).copied()
                        }
                    };
                    if let Some((key, value)) = next {
                        stack.push(EncodeOp::Map);
                        stack.push(EncodeOp::Term(value));
                        stack.push(EncodeOp::Term(key));
                    } else {
                        if let Some(MapEncode::Sorted(run, _)) = self.maps.pop() {
                            self.sorted.give_back(run);
                        }
                    }
                    continue;
                }
                EncodeOp::StandIn => {
                    let text = self.stand_in.as_mut().expect("stand-in in progress");
                    if let Some(start) = text.written {
                        let end = (start + 256).min(text.text.out.len());
                        out.extend_from_slice(&text.text.out[start..end]);
                        if end == text.text.out.len() {
                            self.stand_in = None;
                            continue;
                        }
                        text.written = Some(end);
                    } else {
                        let done = text.text.go_on(256);
                        let len = text.text.out.len();
                        if len > self.report.expect("stand-ins are for reports") {
                            return Err(EtfError::SystemLimit);
                        }
                        if done {
                            out.push(BINARY_EXT);
                            out.extend_from_slice(&(len as u32).to_be_bytes());
                            text.written = Some(0);
                        }
                    }
                    stack.push(EncodeOp::StandIn);
                    continue;
                }
                EncodeOp::PatchFunSize { start } => {
                    self.patches -= 1;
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
                if CROSSING && self.report.is_some() && crate::atom::is_own(cur.atom_id()) {
                    self.stand_in(cur, out)?;
                    continue;
                }
                encode_atom_as(atom::name(cur.atom_id()).unwrap_or(""), latin1, out);
                continue;
            }
            if cur.is_local_pid() {
                let (node, creation) = local_node();
                let (i, s) = local_pid_parts(cur.pid_id());
                encode_pid(node, i, s, creation, latin1, out);
                continue;
            }
            if cur.is_local_port() {
                if CROSSING {
                    self.stand_in(cur, out)?;
                    continue;
                }
                let (node, creation) = local_node();
                encode_port(node, cur.port_id(), creation, latin1, out);
                continue;
            }
            if cur.is_cons() {
                stack.push(EncodeOp::ListScan {
                    start: cur,
                    cur,
                    len: 0,
                    bytes: true,
                });
                continue;
            }
            if !cur.is_boxed() {
                return Err(EtfError::Unencodable(heap::format_term(cur.0)));
            }
            match term::boxed_view(cur) {
                BoxedView::Resource(_) | BoxedView::ExtPort { .. } | BoxedView::Export { .. } | BoxedView::Fun { .. }
                    if CROSSING =>
                {
                    self.stand_in(cur, out)?;
                }
                BoxedView::Bignum { neg, limbs } => {
                    let bytes = limbs.last().map_or(0, |high| {
                        8 * (limbs.len() - 1) + (64 - high.leading_zeros()).div_ceil(8) as usize
                    });
                    if bytes <= 255 {
                        out.push(SMALL_BIG_EXT);
                        out.push(bytes as u8);
                    } else {
                        out.push(LARGE_BIG_EXT);
                        out.extend_from_slice(&(bytes as u32).to_be_bytes());
                    }
                    out.push(neg as u8);
                    stack.push(EncodeOp::Bignum {
                        limbs,
                        offset: 0,
                        bytes,
                    });
                }
                BoxedView::Float(f) if float_text => {
                    // FLOAT_EXT: "%.20e" in 31 bytes, zero padded.
                    let mut buf = [0u8; crate::float_fmt::FBUF];
                    let legacy = crate::float_fmt::FloatFormat::Legacy;
                    let text = crate::float_fmt::format(f, legacy, &mut buf)
                        .ok_or_else(|| EtfError::Unencodable(heap::format_term(cur.0)))?;
                    let mut field = [0u8; 31];
                    field[..text.len()].copy_from_slice(text);
                    out.push(FLOAT_EXT);
                    out.extend_from_slice(&field);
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
                    stack.push(EncodeOp::Terms(elems));
                }
                BoxedView::Map => {
                    out.push(MAP_EXT);
                    out.extend_from_slice(&(map::size(cur) as u32).to_be_bytes());
                    match map::flat_parts(cur).filter(|(keys, _)| map::is_in_order(cur) || keys.len() <= 16 * scope::WIDE && map::has_ordered_flat_parts(cur)) {
                        Some((keys, values)) => self.maps.push(MapEncode::InOrder { keys, values, next: 0 }),
                        None => {
                            let sorting = Sorting::new(&mut self.sorted, map::size(cur));
                            self.ordering = Some(Box::new(Ordering { entries: map::Entries::new(cur), sorting }));
                        }
                    }
                    stack.push(EncodeOp::Map);
                }
                BoxedView::Record => {
                    let n = record::field_count(cur);
                    out.push(RECORD_EXT);
                    out.extend_from_slice(&(n as u32).to_be_bytes());
                    out.push(u8::from(record::exported(cur)));
                    encode_atom_as(
                        atom::name(record::module(cur).atom_id()).unwrap_or(""),
                        latin1,
                        out,
                    );
                    encode_atom_as(
                        atom::name(record::name(cur).atom_id()).unwrap_or(""),
                        latin1,
                        out,
                    );
                    stack.push(EncodeOp::RecordValues {
                        record: cur,
                        index: 0,
                    });
                    stack.push(EncodeOp::RecordFields {
                        record: cur,
                        index: 0,
                    });
                }
                BoxedView::Bitstring => {
                    let bits = binary::bit_size(cur);
                    let nbytes = bits.div_ceil(8);
                    if bits.is_multiple_of(8) {
                        out.push(BINARY_EXT);
                        out.extend_from_slice(&(nbytes as u32).to_be_bytes());
                    } else {
                        out.push(BIT_BINARY_EXT);
                        out.extend_from_slice(&(nbytes as u32).to_be_bytes());
                        out.push((bits % 8) as u8);
                    }
                    stack.push(EncodeOp::Bitstring {
                        term: cur,
                        offset: 0,
                        bits,
                    });
                }
                BoxedView::ExtPid {
                    node,
                    id,
                    serial,
                    creation,
                } => encode_pid(node.0, id, serial, creation, latin1, out),
                BoxedView::ExtPort { node, id, creation } => {
                    encode_port(node.0, id, creation, latin1, out)
                }
                BoxedView::LocalRef => {
                    let (node, creation) = local_node();
                    match term::alias_ref_words(cur) {
                        Some(words) => encode_ref(node, creation, &words, latin1, out),
                        None => {
                            let (words, len) = term::local_ref_words(cur);
                            encode_ref(node, creation, &words[..len], latin1, out);
                        }
                    }
                }
                BoxedView::ExtRef {
                    node,
                    creation,
                    words,
                    len,
                } => encode_ref(node.0, creation, &words[..len], latin1, out),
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
                        latin1,
                        out,
                    );
                }
                BoxedView::Export {
                    module,
                    function,
                    arity,
                } => {
                    out.push(EXPORT_EXT);
                    encode_atom_as(atom::name(module.atom_id()).unwrap_or(""), latin1, out);
                    encode_atom_as(atom::name(function.atom_id()).unwrap_or(""), latin1, out);
                    out.push(SMALL_INTEGER_EXT);
                    out.push(arity);
                }
                BoxedView::Fun { entry, free } => {
                    let start = out.len();
                    let uniq = program::written_uniq(entry);
                    out.push(NEW_FUN_EXT);
                    out.extend_from_slice(&[0; 4]); // patched by PatchFunSize
                    out.push(entry.arity as u8);
                    out.extend_from_slice(&uniq);
                    out.extend_from_slice(&entry.index.to_be_bytes());
                    out.extend_from_slice(&(free.len() as u32).to_be_bytes());
                    // Module, OldIndex, OldUniq, Pid:
                    encode_atom_as(
                        atom::name(Eterm(entry.module).atom_id()).unwrap_or(""),
                        latin1,
                        out,
                    );
                    encode_int(entry.index as i128, out);
                    encode_int(entry.uniq as i128, out);
                    let (node, creation) = local_node();
                    encode_pid(node, 0, 0, creation, latin1, out);
                    stack.push(EncodeOp::PatchFunSize { start });
                    self.patches += 1;
                    stack.push(EncodeOp::Terms(free));
                }
                BoxedView::Unknown(_) => {
                    return Err(EtfError::Unencodable(heap::format_term(cur.0)))
                }
            }
        }
        Ok((work, false))
    }
}

/// Appends the encoding of `t` without the version byte (dist payloads).
pub fn encode_term(t: Term, out: &mut Vec<u8>) -> Result<(), EtfError> {
    let mut state = EncodeState::new(t);
    while !state.step(AT_ONCE, out)?.1 {}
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
    encode_atom_as(name, false, out)
}

/// `latin1` (minor version 0 or 1): an atom whose characters latin1 holds is `ATOM_EXT` with
/// its latin1 bytes, as OTP 29.1.2 writes it; any other atom is UTF-8 either way.
fn encode_atom_as(name: &str, latin1: bool, out: &mut Vec<u8>) {
    if latin1 && name.chars().all(|c| u32::from(c) <= 0xFF) {
        out.push(ATOM_EXT);
        out.extend_from_slice(&(name.chars().count() as u16).to_be_bytes());
        out.extend(name.chars().map(|c| u32::from(c) as u8));
        return;
    }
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

fn encode_pid(node: Term, id: u32, serial: u32, creation: u32, latin1: bool, out: &mut Vec<u8>) {
    out.push(NEW_PID_EXT);
    encode_atom_as(heap::atom_text(node).unwrap_or(""), latin1, out);
    out.extend_from_slice(&id.to_be_bytes());
    out.extend_from_slice(&serial.to_be_bytes());
    out.extend_from_slice(&creation.to_be_bytes());
}

/// Every port is `V4_PORT_EXT`, as OTP 29.1.2 writes it.
fn encode_port(node: Term, id: u64, creation: u32, latin1: bool, out: &mut Vec<u8>) {
    out.push(V4_PORT_EXT);
    encode_atom_as(heap::atom_text(node).unwrap_or(""), latin1, out);
    out.extend_from_slice(&id.to_be_bytes());
    out.extend_from_slice(&creation.to_be_bytes());
}

fn encode_ref(node: Term, creation: u32, words: &[u32], latin1: bool, out: &mut Vec<u8>) {
    out.push(NEWER_REFERENCE_EXT);
    out.extend_from_slice(&(words.len() as u16).to_be_bytes());
    encode_atom_as(heap::atom_text(node).unwrap_or(""), latin1, out);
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
        tuple: crate::heap::TupleBuilder,
    },
    List {
        list: crate::heap::ListBuilder,
        remaining: usize,
    },
    Map {
        /// What this one is within ([`DecodeState::map`]).
        outer: usize,
        pending_key: Option<Term>,
        remaining_pairs: usize,
    },
    Fun {
        start: usize,
        size: usize,
        arity: u8,
        uniq: [u8; 16],
        index: u32,
        module: Term,
        /// Receives `[old_index, old_uniq, pid, free0..free(nfree-1)]`.
        items: Run,
        remaining: usize,
    },
}

// Nothing has to be given back for each of what is within each other, however deep.
const _: () = assert!(!core::mem::needs_drop::<DecodeFrame>() && !core::mem::needs_drop::<MapEncode>());

enum DecodeLeaf {
    Bytes {
        end: usize,
        bits: Option<u64>,
        bytes: Vec<u8>,
    },
    String {
        end: usize,
        list: crate::heap::ListBuilder,
    },
    Big {
        end: usize,
        negative: bool,
        limbs: Vec<u64>,
    },
    InternalBig {
        end: usize,
        integer: crate::heap::BignumBuilder,
    },
    /// Of a record of many fields: it, with the names so far, and those.
    RecordFields {
        record: crate::heap::TupleBuilder,
        names: Box<Names>,
    },
    Map { outer: usize },
}

/// The names of a record's fields, which are put in order to see whether one comes twice.
struct Names {
    /// So many are still to be read.
    left: usize,
    read: Runs<(Eterm, Eterm)>,
    sorting: Sorting,
    /// Those before this one are none of those after it.
    checked: usize,
}

impl Names {
    fn new(n: usize) -> Self {
        let mut read = Runs::new();
        let sorting = Sorting::new(&mut read, n);
        Self { left: n, read, sorting, checked: 0 }
    }

    /// Goes on for a unit once all were read: whether each is there once, when that is known.
    fn step(&mut self) -> Option<bool> {
        let mut few = scope::Paced::new(scope::WORDS_PER_RED);
        while few.more() {
            if self.checked == 0 {
                if self.sorting.step(&mut self.read, &mut few)? {
                    self.checked = 1;
                }
                continue;
            }
            let names = self.read.of(self.sorting.sorted());
            let Some(name) = names.get(self.checked) else { return Some(true) };
            if name.0 == names[self.checked - 1].0 {
                return Some(false);
            }
            self.checked += 1;
            few.words(1);
        }
        None
    }
}

#[derive(Default)]
pub(crate) struct DecodeState {
    frames: Row<DecodeFrame>,
    /// The innermost map.
    map: map::MapBuilder,
    terms: Runs<Term>,
    value: Option<Term>,
    leaf: Option<DecodeLeaf>,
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
    /// Refuse what a program may have but not make up: pids, ports, references and closures. The
    /// bytes are those of a scope other than the root's. `fun M:F/A` is a name anybody may write;
    /// whether the scope may call it is asked when it does (`program::is_callable`).
    data_only: bool,
    /// Input produced by the runtime's own crossing encoder: boxed integers and
    /// record definitions were already canonical in the source scope.
    scope_encoding: bool,
}

impl<'a, 'h> Decoder<'a, 'h> {
    pub fn new(data: &'a [u8], heap: &'h mut TermHeap<impl TermAlloc>) -> Self {
        Decoder {
            data,
            pos: 0,
            heap: TermHeap::from_alloc(&mut heap.allocator as &mut dyn TermAlloc),
            safe: false,
            atom_cache: None,
            data_only: false,
            scope_encoding: false,
        }
    }

    pub(crate) fn for_scope(
        data: &'a [u8], heap: &'h mut TermHeap<impl TermAlloc>, known_atoms: bool,
    ) -> Self {
        let mut decoder = Self::new(data, heap);
        decoder.safe = known_atoms;
        decoder.scope_encoding = true;
        decoder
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
            match atom::lookup_existing(text) {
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
            if let Some((id, owner)) = term::alias_ref_parts(words) {
                return crate::heap::make_ref(&mut self.heap, id, owner).0;
            }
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
        let mut state = DecodeState::default();
        loop {
            if let (_, Some(value)) = self.term_step(base_depth, &mut state, AT_ONCE)? {
                return Ok(value);
            }
        }
    }

    pub(crate) fn term_step(
        &mut self,
        base_depth: usize,
        state: &mut DecodeState,
        budget: usize,
    ) -> Result<(usize, Option<Term>), EtfError> {
        let frames = &mut state.frames;
        for work in 0..budget {
            if let Some(val) = state.value.take() {
                let Some(top) = frames.last_mut() else {
                    return Ok((work + 1, Some(val)));
                };
                match top {
                    DecodeFrame::Tuple { tuple } => {
                        tuple.push(Eterm(val));
                        if tuple.remaining() == 0 {
                            let Some(DecodeFrame::Tuple { tuple }) = frames.pop() else {
                                unreachable!()
                            };
                            state.value = Some(tuple.finish().0);
                        }
                    }
                    DecodeFrame::List { list, remaining } => {
                        if *remaining != 0 {
                            list.push(&mut self.heap, Eterm(val));
                            *remaining -= 1;
                        } else {
                            let Some(DecodeFrame::List { list, .. }) = frames.pop() else {
                                unreachable!()
                            };
                            state.value = Some(list.finish(Eterm(val)).0);
                        }
                    }
                    DecodeFrame::Map {
                        pending_key,
                        remaining_pairs,
                        ..
                    } => {
                        if let Some(key) = pending_key.take() {
                            state.map.push(Eterm(key), Eterm(val));
                            *remaining_pairs -= 1;
                            if *remaining_pairs == 0 {
                                let Some(DecodeFrame::Map { outer, .. }) = frames.pop() else {
                                    unreachable!()
                                };
                                state.leaf = Some(DecodeLeaf::Map { outer });
                            }
                        } else {
                            *pending_key = Some(val);
                        }
                    }
                    DecodeFrame::Fun {
                        items, remaining, ..
                    } => {
                        state.terms.put(items, val);
                        *remaining -= 1;
                        if *remaining == 0 {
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
                            let terms = state.terms.of(&items);
                            // Size includes the four-byte size field.
                            if self.pos - start + 4 != size {
                                return Err(EtfError::BadTag(NEW_FUN_EXT));
                            }
                            state.value = Some(self.heap.fun(
                                arity,
                                uniq,
                                index,
                                module,
                                terms[0],
                                terms[1],
                                terms[2],
                                &terms[3..],
                            ));
                            state.terms.give_back(items);
                        }
                    }
                }
                continue;
            }
            if let Some(mut leaf) = state.leaf.take() {
                match &mut leaf {
                    DecodeLeaf::Bytes { end, bits, bytes } => {
                        bytes.extend_from_slice(self.take((*end - self.pos).min(256))?);
                        if *end == self.pos {
                            let bin = crate::heap::make_binary_from_vec(
                                &mut self.heap,
                                core::mem::take(bytes),
                            );
                            state.value = Some(
                                bits.map_or(bin, |bits| {
                                    crate::heap::make_sub_binary(&mut self.heap, bin, 0, bits)
                                })
                                .0,
                            );
                        }
                    }
                    DecodeLeaf::String { end, list } => {
                        let raw = self.take((*end - self.pos).min(16))?;
                        let mut values = [Eterm::NIL; 16];
                        for (value, &byte) in values.iter_mut().zip(raw) {
                            *value = Eterm::small(i64::from(byte));
                        }
                        list.extend(&mut self.heap, &values[..raw.len()]);
                        if *end == self.pos {
                            state.value = Some(core::mem::take(list).finish(Eterm::NIL).0);
                        }
                    }
                    DecodeLeaf::Big {
                        end,
                        negative,
                        limbs,
                    } => {
                        let raw = self.take((*end - self.pos).min(256))?;
                        limbs.extend(raw.chunks(8).map(|raw| {
                            let mut word = [0; 8];
                            word[..raw.len()].copy_from_slice(raw);
                            u64::from_le_bytes(word)
                        }));
                        if *end == self.pos {
                            state.value = Some(self.heap.big_from_mag(*negative, limbs));
                        }
                    }
                    DecodeLeaf::InternalBig { end, integer } => {
                        let raw = self.take((*end - self.pos).min(256))?;
                        let mut words = [0; 32];
                        for (word, raw) in words.iter_mut().zip(raw.chunks(8)) {
                            let mut bytes = [0; 8];
                            bytes[..raw.len()].copy_from_slice(raw);
                            *word = u64::from_le_bytes(bytes);
                        }
                        if integer.write_limbs(&words[..raw.len().div_ceil(8)]) {
                            let DecodeLeaf::InternalBig { integer, .. } = leaf else { unreachable!() };
                            state.value = Some(integer.finish().0);
                            continue;
                        }
                    }
                    DecodeLeaf::RecordFields { record, names } => {
                        if names.left != 0 {
                            let name = Eterm(self.atom()?);
                            record.push(name);
                            names.sorting.push(&mut names.read, (name, Eterm::NIL));
                            names.left -= 1;
                        } else if let Some(is_each_once) = names.step() {
                            if !is_each_once {
                                return Err(EtfError::BadTag(RECORD_EXT));
                            }
                            let DecodeLeaf::RecordFields { record, .. } = leaf else { unreachable!() };
                            frames.push(DecodeFrame::Tuple { tuple: record });
                            continue;
                        }
                    }
                    DecodeLeaf::Map { outer } => {
                        let left = budget - work;
                        let (used, done) = state.map.step(&mut self.heap, left);
                        if let Some(map) = done {
                            // A key twice (exactly equal) is invalid, as in OTP 29.1.2.
                            if map::size(map) != state.map.len() {
                                return Err(EtfError::BadTag(MAP_EXT));
                            }
                            state.map.unnest(*outer);
                            state.value = Some(map.0);
                            return Ok((work + used, None));
                        }
                        if scope::current().is_ending() {
                            return Err(EtfError::SystemLimit);
                        }
                        state.leaf = Some(leaf);
                        return Ok((work + used.max(left), None));
                    }
                }
                if state.value.is_none() {
                    state.leaf = Some(leaf);
                }
                continue;
            }
            if base_depth + frames.len() > MAX_DEPTH {
                return Err(EtfError::TooDeep);
            }
            let tag = self.u8()?;
            let val: Term = match tag {
                PID_EXT | NEW_PID_EXT | PORT_EXT | NEW_PORT_EXT | V4_PORT_EXT | REFERENCE_EXT
                | NEW_REFERENCE_EXT | NEWER_REFERENCE_EXT | NEW_FUN_EXT
                    if self.data_only =>
                {
                    return Err(EtfError::BadTag(tag));
                }
                SMALL_INTEGER_EXT => heap::small(self.u8()? as i64),
                INTEGER_EXT => heap::small(self.u32()? as i32 as i64),
                SMALL_BIG_EXT | LARGE_BIG_EXT => {
                    let n = if tag == SMALL_BIG_EXT {
                        self.u8()? as usize
                    } else {
                        self.u32()? as usize
                    };
                    // OTP checks the byte count before trimming high zero bytes
                    // (`external.c`, `decoded_size`).
                    if n > crate::bignum::BIG_ARITY_MAX * 8 {
                        return Err(EtfError::BadTag(tag));
                    }
                    let neg = self.u8()? != 0;
                    let end = self.checked_end(n)?;
                    if self.scope_encoding && n > 256 {
                        let words = n.div_ceil(8);
                        if !scope::has_room((words + 1) * size_of::<u64>()) {
                            return Err(EtfError::SystemLimit);
                        }
                        state.leaf = Some(DecodeLeaf::InternalBig {
                            end,
                            integer: crate::heap::BignumBuilder::new(&mut self.heap, neg, words),
                        });
                        continue;
                    }
                    state.leaf = Some(DecodeLeaf::Big {
                        end,
                        negative: neg,
                        limbs: Vec::new(),
                    });
                    continue;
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
                    let end = self.checked_end(n)?;
                    state.leaf = Some(DecodeLeaf::String {
                        end,
                        list: Default::default(),
                    });
                    continue;
                }
                BINARY_EXT | BIT_BINARY_EXT => {
                    let n = self.u32()? as usize;
                    let last_bits = if tag == BIT_BINARY_EXT { self.u8()? } else { 8 };
                    // OTP 29.1.2 refuses an empty BIT_BINARY_EXT whatever its bit count.
                    if tag == BIT_BINARY_EXT && n == 0 {
                        return Err(EtfError::BadTag(tag));
                    }
                    if n != 0 && !(1..=8).contains(&last_bits) {
                        return Err(EtfError::BadTag(tag));
                    }
                    let bits = (n != 0 && last_bits != 8)
                        .then(|| (n as u64 - 1) * 8 + u64::from(last_bits));
                    let end = self.checked_end(n)?;
                    let mut bytes = Vec::new();
                    if self.scope_encoding {
                        bytes.try_reserve_exact(n).map_err(|_| EtfError::SystemLimit)?;
                    }
                    state.leaf = Some(DecodeLeaf::Bytes { end, bits, bytes });
                    continue;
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
                    // `[safe]` (OTP 29.1.2 `erts_active_export_entry`): only a function that
                    // exists, so decoding cannot name code that is not there.
                    if self.safe
                        && !crate::exports::export_exists(Eterm(m), Eterm(f), u32::from(a))
                    {
                        return Err(EtfError::BadTag(EXPORT_EXT));
                    }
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
                        // Tuples in tuples may each claim the bytes that follow them all.
                        if n > scope::WIDE && !scope::has_room(8 * n) {
                            return Err(EtfError::SystemLimit);
                        }
                        frames.push(DecodeFrame::Tuple {
                            tuple: crate::heap::TupleBuilder::new(&mut self.heap, n),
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
                        list: Default::default(),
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
                            outer: state.map.nest(),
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
                    // OTP 29.1.2 `external.c` `dec_term`: flags bit 0 is `is_exported`, the
                    // other bits are reserved and must be zero; duplicate field names are invalid.
                    let exported = match self.u8()? {
                        0 => false,
                        1 => true,
                        _ => return Err(EtfError::BadTag(RECORD_EXT)),
                    };
                    let module = self.atom()?;
                    let name = self.atom()?;
                    // Of the record, and twice of the names with room for something else.
                    if n > scope::WIDE && !scope::has_room((2 * n + 4 + 4 * n) * size_of::<Term>()) {
                        return Err(EtfError::SystemLimit);
                    }
                    let mut record = record::begin(&mut self.heap, Eterm(module), Eterm(name), exported, n);
                    if n > scope::WIDE {
                        state.leaf = Some(DecodeLeaf::RecordFields { record, names: Box::new(Names::new(n)) });
                        continue;
                    }
                    let mut names = Vec::with_capacity(n);
                    for _ in 0..n {
                        names.push(self.atom()?);
                        record.push(Eterm(names[names.len() - 1]));
                    }
                    names.sort_unstable();
                    if names.windows(2).any(|two| two[0] == two[1]) {
                        return Err(EtfError::BadTag(RECORD_EXT));
                    }
                    if n != 0 {
                        frames.push(DecodeFrame::Tuple { tuple: record });
                        continue;
                    }
                    record.finish().0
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
                        items: state.terms.make(total),
                        remaining: total,
                    });
                    continue;
                }
                other => return Err(EtfError::BadTag(other)),
            };

            state.value = Some(val);
        }
        Ok((budget, None))
    }

    fn checked_end(&self, n: usize) -> Result<usize, EtfError> {
        self.pos
            .checked_add(n)
            .filter(|&end| end <= self.data.len())
            .ok_or(EtfError::Truncated)
    }
}

enum DecodeStage {
    Header,
    Compressed(zlib::Inflater, usize),
    Term,
    Local(LocalHash, Term),
}

pub(crate) struct DecodeJob {
    stage: DecodeStage,
    data: Option<Vec<u8>>,
    safe: bool,
    pos: usize,
    state: DecodeState,
    checksum: Option<(usize, u32)>,
}

impl DecodeJob {
    pub(crate) fn new(safe: bool) -> Self {
        Self {
            stage: DecodeStage::Header,
            data: None,
            safe,
            pos: 0,
            state: DecodeState::default(),
            checksum: None,
        }
    }

    pub(crate) fn step(
        &mut self,
        input: &[u8],
        heap: &mut TermHeap<impl TermAlloc>,
        mut budget: usize,
    ) -> Result<(usize, Option<(Term, usize)>), EtfError> {
        let initial = budget;
        while budget != 0 {
            let data = self.data.as_deref().unwrap_or(input);
            match &mut self.stage {
                DecodeStage::Header => {
                    budget -= 1;
                    if self.data.is_none() && self.pos == 0 {
                        let version = *input.first().ok_or(EtfError::Truncated)?;
                        if version != VERSION {
                            return Err(EtfError::BadVersion(version));
                        }
                        if input.get(1) == Some(&COMPRESSED) {
                            let size = u32::from_be_bytes(
                                input
                                    .get(2..6)
                                    .ok_or(EtfError::Truncated)?
                                    .try_into()
                                    .expect("4 bytes"),
                            ) as usize;
                            self.stage =
                                DecodeStage::Compressed(zlib::Inflater::new(size, true), size);
                            continue;
                        }
                        self.pos = 1;
                    }
                    if data.get(self.pos) == Some(&LOCAL_EXT) {
                        let mut decoder = Decoder::new(data, heap);
                        decoder.pos = self.pos + 1;
                        let expected = decoder.u32()?;
                        self.pos = decoder.pos;
                        self.checksum = Some((self.pos, expected));
                    }
                    self.stage = DecodeStage::Term;
                }
                DecodeStage::Compressed(stream, size) => {
                    budget = budget.saturating_sub(32);
                    if stream
                        .step(&input[6..])
                        .map_err(|_| EtfError::BadCompressed)?
                    {
                        let expected = *size;
                        let DecodeStage::Compressed(stream, _) =
                            core::mem::replace(&mut self.stage, DecodeStage::Header)
                        else {
                            unreachable!();
                        };
                        let (data, _) = stream.finish();
                        if data.len() != expected {
                            return Err(EtfError::BadCompressed);
                        }
                        self.data = Some(data);
                    }
                }
                DecodeStage::Term => {
                    let mut decoder = Decoder::new(data, heap);
                    decoder.pos = self.pos;
                    decoder.safe = self.safe;
                    decoder.data_only = !scope::current().makes_identities();
                    let (used, term) = decoder.term_step(0, &mut self.state, budget)?;
                    budget = budget.saturating_sub(used.max(1));
                    self.pos = decoder.pos;
                    if let Some(term) = term {
                        if self.data.is_some() && self.pos != data.len() {
                            return Err(EtfError::Trailing);
                        }
                        if let Some((start, _)) = self.checksum {
                            self.stage = DecodeStage::Local(LocalHash::new(self.pos - start), term);
                        } else {
                            let used = if self.data.is_some() {
                                input.len()
                            } else {
                                self.pos
                            };
                            return Ok((initial - budget, Some((term, used))));
                        }
                    }
                }
                DecodeStage::Local(hash, _) => {
                    budget -= 1;
                    let (start, expected) = self.checksum.expect("local ETF has a checksum");
                    if hash.step(&data[start..self.pos]) {
                        let DecodeStage::Local(hash, term) =
                            core::mem::replace(&mut self.stage, DecodeStage::Term)
                        else {
                            unreachable!();
                        };
                        if hash.finish() != expected {
                            return Err(EtfError::BadTag(LOCAL_EXT));
                        }
                        let used = if self.data.is_some() {
                            input.len()
                        } else {
                            self.pos
                        };
                        return Ok((initial - budget, Some((term, used))));
                    }
                }
            }
        }
        Ok((initial, None))
    }
}

/// `binary_to_term/1,2` returning the term and the number of bytes consumed.
pub fn decode_prefix(
    data: &[u8],
    h: &mut TermHeap<impl TermAlloc>,
    safe: bool,
) -> Result<(Term, usize), EtfError> {
    let mut job = DecodeJob::new(safe);
    loop {
        if let (_, Some(result)) = job.step(data, h, AT_ONCE)? {
            return Ok(result);
        }
    }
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

    /// What is kept of maps that are within each other is in few pieces of memory at any time.
    #[test]
    fn what_is_given_up_in_deep_maps_is_given_back_at_once() {
        const DEPTH: usize = 20_000;
        let mut h = crate::heap::HeapFrag::new();
        let map = (0..DEPTH).fold(Eterm::NIL, |inner, _| {
            let pairs: Vec<_> = (0..40).map(|i| (Eterm::small(i), if i == 0 { inner } else { Eterm::NIL })).collect();
            map::from_pairs(&mut h, &pairs)
        });
        // A piece holds thousands of entries.
        let few = 2 * 40 * DEPTH / 4096;
        let (mut encoding, mut bytes, mut deep) = (EncodeState::new(map.0), vec![VERSION], 0);
        while !encoding.step(1000, &mut bytes).unwrap().1 {
            deep = deep.max(encoding.maps.len());
            assert!(encoding.maps.pieces() + encoding.sorted.pieces() + encoding.stack.pieces() < few);
        }
        assert!(deep > DEPTH - 100);
        let (mut decoding, mut to, mut deep) = (DecodeJob::new(false), TermHeap::from_alloc(crate::heap::HeapFrag::new()), 0);
        let back = loop {
            if let Some((term, _)) = decoding.step(&bytes, &mut to, 1000).unwrap().1 {
                break term;
            }
            let state = &decoding.state;
            deep = deep.max(state.frames.len());
            assert!(state.frames.pieces() + state.terms.pieces() + state.map.pieces() < few);
        };
        assert!(deep > DEPTH - 100);
        assert!(term::eq_exact(Eterm(back), map));
    }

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
        let atom = |name| Eterm(heap::mk_atom(name));
        let rec = record::make(&mut h, atom("rec_mod"), atom("pt"), false, &[atom("x"), atom("y")], &[Eterm::small(10), Eterm::small(20)]).0;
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

    /// The names of a record's fields are each there once, however many they are.
    #[test]
    fn a_record_of_many_fields_has_each_once() {
        let mut h = crate::heap::HeapFrag::new();
        for n in [1, scope::WIDE, scope::WIDE + 1, 3000] {
            let name = |i: usize| Eterm::from_atom(atom::intern(&format!("etf_field_{}", i * 7 % n)).unwrap());
            let mut names: Vec<_> = (0..n).map(name).collect();
            let values: Vec<_> = (0..n).map(|i| Eterm::small(i as i64)).collect();
            for twice in [false, true] {
                if twice && n > 1 {
                    names[n - 1] = names[n / 3];
                }
                let record = record::make(&mut h, Eterm::OK, Eterm::ERROR, true, &names, &values);
                let bytes = encode(record.0).unwrap();
                let (mut job, mut to) = (DecodeJob::new(false), TermHeap::from_alloc(crate::heap::HeapFrag::new()));
                let mut turns = 0;
                let back = loop {
                    turns += 1;
                    match job.step(&bytes, &mut to, 100) {
                        Ok((_, None)) => {}
                        Ok((_, Some((term, _)))) => break Ok(term),
                        Err(e) => break Err(e),
                    }
                };
                match back {
                    Ok(term) => assert!(!(twice && n > 1) && term::eq_exact(Eterm(term), record)),
                    Err(e) => assert!(twice && matches!(e, EtfError::BadTag(RECORD_EXT)), "{n}: {e}"),
                }
                assert!(n < 3000 || turns > 30, "{turns}");
            }
        }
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
                local: true,
                ..Default::default()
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
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(local_comp[0], VERSION);
        assert_eq!(local_comp[1], COMPRESSED);
        let dec_comp = decode(&local_comp, &mut h2).unwrap();
        assert_eq!(encode(dec_comp).unwrap(), encode(big).unwrap());
    }
}
