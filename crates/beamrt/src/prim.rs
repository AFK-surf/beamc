//! `beamrt_prim(ctx, desc, nargs)`: the generic primitive helper of beamc-compiled code.
//!
//! Compiled code stores the operands of a `PrimOp` in `ctx.x_regs[0..nargs]` and passes the
//! program-global index of its descriptor in `beamc_prim_table` (opcode + serialized payload,
//! see `beamc_core::encode::serialize_prim`). Boolean tests return 0/1; every other
//! primitive returns 1 with its results in `x_regs[0..]`, or 0 with an exception pending
//! (the compiled code then takes the instruction's `fail` edge or propagates it).
//!
//! Binary match contexts are ordinary sub-binary objects tagged with [`MATCH_CTX_FLAG`] in
//! their offset word: `[hdr(SUB_BIN, 3), remaining_bits, position | FLAG, orig_binary]`. They
//! are created per `bs_start_match` and advanced in place.

use crate::bif::Exc;
use crate::binary::{self, BadArg, BsMatchState, BsSegment};
use crate::exports::{fail, record_exception, ExcTrace};
use crate::heap;
use crate::process::{from_ctx, Process, ProcessCtx};
use crate::term::{self, Eterm};
use crate::{gc, map, record};
use beamc_core::abi;
use beamc_core::encode::{RECORD_REF_ANY, RECORD_REF_EXTERNAL, RECORD_REF_LOCAL, RECORD_SCOPE_MODULE};
use beamc_core::abi_names::tables::{
    PackedPrimHeader, PrimTableEntry, ReflectionBlock, TableHeader, PACKED_PRIM_BLOCK_BYTES,
    PACKED_PRIM_TABLE as PACKED_PRIM_FLAG, REFLECTION_RAW_BLOCK,
};
use beamc_core::abi_names::term_layout::{SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE};
use beamc_core::abi_names::PRIM_BRANCH_ONLY;
use core::mem::{offset_of, size_of};
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};

/// Marks a sub-binary as a (mutable, private) binary match context.
pub use beamc_core::abi_names::term_layout::MATCH_CTX_FLAG;

const PRIM_ENTRY_BLOCK_COUNT: usize = PACKED_PRIM_BLOCK_BYTES / size_of::<PrimTableEntry>();

struct PackedPrimTable {
    count: u64,
    entry_blocks: crate::lazy_blocks::LazyBlocks,
    blob_starts: &'static [u32],
    blob_blocks: crate::lazy_blocks::LazyBlocks,
}

/// Read by every generic primitive call: kept off lines that other globals write.
static PRIM_TABLE: crate::pad::CachePadded<AtomicUsize> = crate::pad::CachePadded::new(AtomicUsize::new(0));
static PACKED_PRIM_TABLE: crate::pad::CachePadded<AtomicPtr<PackedPrimTable>> =
    crate::pad::CachePadded::new(AtomicPtr::new(core::ptr::null_mut()));

const PRIM_DESC_CACHE_SIZE: usize = 256;
const _: () = assert!(PRIM_DESC_CACHE_SIZE.is_power_of_two());

#[derive(Clone, Copy)]
struct PrimDescEntry {
    packed_ptr: usize,
    desc: u64,
    op: u32,
    p: *const u8,
    off: usize,
}

impl PrimDescEntry {
    const EMPTY: Self = Self {
        packed_ptr: 0,
        desc: u64::MAX,
        op: 0,
        p: core::ptr::null(),
        off: 0,
    };
}

thread_local! {
    static PRIM_DESC_CACHE: [core::cell::Cell<PrimDescEntry>; PRIM_DESC_CACHE_SIZE] =
        const { [const { core::cell::Cell::new(PrimDescEntry::EMPTY) }; PRIM_DESC_CACHE_SIZE] };
}

unsafe fn parse_packed_prim(addr: usize) -> Option<PackedPrimTable> {
    if !addr.is_multiple_of(core::mem::align_of::<u32>()) {
        return None;
    }
    let base = addr as *const u8;
    let count = rd_u32(base.wrapping_add(offset_of!(TableHeader, count))) as u64;
    let hdr_ptr = base.wrapping_add(size_of::<TableHeader>());
    let entry_block_cnt = rd_u32(hdr_ptr.wrapping_add(offset_of!(PackedPrimHeader, entry_blocks))) as usize;
    let blob_block_cnt = rd_u32(hdr_ptr.wrapping_add(offset_of!(PackedPrimHeader, blob_blocks))) as usize;
    let entry_recs_bytes = entry_block_cnt.checked_mul(size_of::<ReflectionBlock>())?;
    let blob_starts_bytes = blob_block_cnt.checked_mul(size_of::<u32>())?;
    let blob_recs_bytes = blob_block_cnt.checked_mul(size_of::<ReflectionBlock>())?;
    let mut cur = hdr_ptr.wrapping_add(size_of::<PackedPrimHeader>());
    let entry_recs = core::slice::from_raw_parts(cur.cast::<ReflectionBlock>(), entry_block_cnt);
    cur = cur.wrapping_add(entry_recs_bytes);
    let blob_starts = core::slice::from_raw_parts(cur.cast::<u32>(), blob_block_cnt);
    cur = cur.wrapping_add(blob_starts_bytes);
    let blob_recs = core::slice::from_raw_parts(cur.cast::<ReflectionBlock>(), blob_block_cnt);
    cur = cur.wrapping_add(blob_recs_bytes);
    let entry_payload_len = entry_recs.last().map_or(0, |b| {
        b.offset as usize + (b.len & !REFLECTION_RAW_BLOCK) as usize
    });
    let entry_payload = core::slice::from_raw_parts(cur, entry_payload_len);
    cur = cur.wrapping_add(entry_payload_len);
    let blob_payload_len = blob_recs.last().map_or(0, |b| {
        b.offset as usize + (b.len & !REFLECTION_RAW_BLOCK) as usize
    });
    let blob_payload = core::slice::from_raw_parts(cur, blob_payload_len);
    let entry_blocks = crate::lazy_blocks::LazyBlocks::from_parts(entry_recs, entry_payload)?;
    let blob_blocks = crate::lazy_blocks::LazyBlocks::from_parts(blob_recs, blob_payload)?;
    Some(PackedPrimTable {
        count,
        entry_blocks,
        blob_starts,
        blob_blocks,
    })
}

/// Registers the compiled program's `beamc_prim_table`.
pub fn set_prim_table(addr: usize) {
    PRIM_TABLE.store(addr, Ordering::Release);
    if addr != 0 {
        let extra = unsafe { rd_u32((addr as *const u8).wrapping_add(offset_of!(TableHeader, extra))) };
        if extra == PACKED_PRIM_FLAG {
            let packed = unsafe { parse_packed_prim(addr) }
                .expect("invalid packed beamc_prim_table");
            let ptr = Box::into_raw(Box::new(packed));
            PACKED_PRIM_TABLE.store(ptr, Ordering::Release);
            return;
        }
    }
    PACKED_PRIM_TABLE.store(core::ptr::null_mut(), Ordering::Release);
}

#[doc(hidden)]
pub unsafe fn read_descriptor_bytes_for_test(desc: u64, len: usize) -> Option<(u32, Vec<u8>)> {
    let (op, rd) = descriptor(desc)?;
    if len == 0 {
        return Some((op, Vec::new()));
    }
    let slice = core::slice::from_raw_parts(rd.p.add(rd.off), len);
    Some((op, slice.to_vec()))
}

// Opcodes of `beamc_core::encode::serialize_prim` (single source of truth in `beamc_core::ssa`).
const OP_TYPE_TEST: u32 = beamc_core::encode::PRIM_TYPE_TEST;
const OP_IS_FUNCTION_ARITY: u32 = beamc_core::encode::PRIM_IS_FUNCTION_ARITY;
const OP_TEST_ARITY: u32 = beamc_core::encode::PRIM_TEST_ARITY;
const OP_IS_TAGGED_TUPLE: u32 = beamc_core::encode::PRIM_IS_TAGGED_TUPLE;
const OP_IS_NATIVE_RECORD: u32 = beamc_core::encode::PRIM_IS_NATIVE_RECORD;
const OP_IS_RECORD_ACCESSIBLE: u32 = beamc_core::encode::PRIM_IS_RECORD_ACCESSIBLE;
const OP_CMP: u32 = beamc_core::encode::PRIM_CMP;
const OP_HAS_MAP_FIELDS: u32 = beamc_core::encode::PRIM_HAS_MAP_FIELDS;
const OP_TUPLE_SET_ELEMENT: u32 = beamc_core::encode::PRIM_TUPLE_SET_ELEMENT;
const OP_UPDATE_RECORD: u32 = beamc_core::encode::PRIM_UPDATE_RECORD;
const OP_MAP_GET_ELEMENTS: u32 = beamc_core::encode::PRIM_MAP_GET_ELEMENTS;
const OP_MAP_PUT_ASSOC: u32 = beamc_core::encode::PRIM_MAP_PUT_ASSOC;
const OP_MAP_PUT_EXACT: u32 = beamc_core::encode::PRIM_MAP_PUT_EXACT;
const OP_PUT_RECORD: u32 = beamc_core::encode::PRIM_PUT_RECORD;
const OP_GET_RECORD_ELEMENTS: u32 = beamc_core::encode::PRIM_GET_RECORD_ELEMENTS;
const OP_GET_RECORD_FIELD: u32 = beamc_core::encode::PRIM_GET_RECORD_FIELD;
const OP_GET_EXCEPTION: u32 = beamc_core::encode::PRIM_GET_EXCEPTION;
const OP_CATCH_VALUE: u32 = beamc_core::encode::PRIM_CATCH_VALUE;
const OP_BUILD_STACKTRACE: u32 = beamc_core::encode::PRIM_BUILD_STACKTRACE;
const OP_RAW_RAISE: u32 = beamc_core::encode::PRIM_RAW_RAISE;
const OP_RE_RAISE: u32 = beamc_core::encode::PRIM_RE_RAISE;
const OP_RAISE: u32 = beamc_core::encode::PRIM_RAISE;
const OP_FLOAT_FROM_TERM: u32 = beamc_core::encode::PRIM_FLOAT_FROM_TERM;
const OP_FLOAT_UNBOX: u32 = beamc_core::encode::PRIM_FLOAT_UNBOX;
const OP_FLOAT_BOX: u32 = beamc_core::encode::PRIM_FLOAT_BOX;
const OP_FLOAT_ARITH: u32 = beamc_core::encode::PRIM_FLOAT_ARITH;
const OP_CHECK_TIMEOUT: u32 = beamc_core::encode::PRIM_CHECK_TIMEOUT;
const OP_RECV_NEXT: u32 = beamc_core::encode::PRIM_RECV_NEXT;
const OP_RECV_TIMEOUT: u32 = beamc_core::encode::PRIM_RECV_TIMEOUT;
const OP_RECV_MARKER_RESERVE: u32 = beamc_core::encode::PRIM_RECV_MARKER_RESERVE;
const OP_RECV_MARKER_BIND: u32 = beamc_core::encode::PRIM_RECV_MARKER_BIND;
const OP_RECV_MARKER_USE: u32 = beamc_core::encode::PRIM_RECV_MARKER_USE;
const OP_RECV_MARKER_CLEAR: u32 = beamc_core::encode::PRIM_RECV_MARKER_CLEAR;
const OP_BS_START_MATCH: u32 = beamc_core::encode::PRIM_BS_START_MATCH;
const OP_BS_GET_POSITION: u32 = beamc_core::encode::PRIM_BS_GET_POSITION;
const OP_BS_SET_POSITION: u32 = beamc_core::encode::PRIM_BS_SET_POSITION;
const OP_BS_GET_TAIL: u32 = beamc_core::encode::PRIM_BS_GET_TAIL;
const OP_BS_TEST_TAIL: u32 = beamc_core::encode::PRIM_BS_TEST_TAIL;
const OP_BS_TEST_UNIT: u32 = beamc_core::encode::PRIM_BS_TEST_UNIT;
const OP_BS_ENSURE_AT_LEAST: u32 = beamc_core::encode::PRIM_BS_ENSURE_AT_LEAST;
const OP_BS_ENSURE_EXACTLY: u32 = beamc_core::encode::PRIM_BS_ENSURE_EXACTLY;
const OP_BS_MATCH_STRING: u32 = beamc_core::encode::PRIM_BS_MATCH_STRING;
const OP_BS_EQUAL: u32 = beamc_core::encode::PRIM_BS_EQUAL;
const OP_BS_GET: u32 = beamc_core::encode::PRIM_BS_GET;
const OP_BS_SKIP: u32 = beamc_core::encode::PRIM_BS_SKIP;
const OP_BS_INIT_WRITABLE: u32 = beamc_core::encode::PRIM_BS_INIT_WRITABLE;
const OP_BS_CREATE_BIN: u32 = beamc_core::encode::PRIM_BS_CREATE_BIN;
const OP_NIF_START: u32 = beamc_core::encode::PRIM_NIF_START;

// `encode::bs_kind_code` (single source of truth in `beamc_core::ssa`).
const BSK_INTEGER: u32 = beamc_core::encode::BSK_INTEGER;
const BSK_FLOAT: u32 = beamc_core::encode::BSK_FLOAT;
const BSK_BINARY: u32 = beamc_core::encode::BSK_BINARY;
const BSK_UTF8: u32 = beamc_core::encode::BSK_UTF8;
const BSK_UTF16: u32 = beamc_core::encode::BSK_UTF16;
const BSK_UTF32: u32 = beamc_core::encode::BSK_UTF32;
const BSK_STRING: u32 = beamc_core::encode::BSK_STRING;
const BSK_APPEND: u32 = beamc_core::encode::BSK_APPEND;
const BSK_PRIVATE_APPEND: u32 = beamc_core::encode::BSK_PRIVATE_APPEND;

/// BEAM `field_flags` (`beamc_core::ssa::BS_FLAG_*`) → `binary::BS_FLAG_*`.
#[inline(always)]
pub(crate) fn rt_flags(f: u32) -> u32 {
    let mut r = 0;
    if f & beamc_core::ssa::BS_FLAG_LITTLE != 0 {
        r |= binary::BS_FLAG_LITTLE;
    }
    if f & beamc_core::ssa::BS_FLAG_SIGNED != 0 {
        r |= binary::BS_FLAG_SIGNED;
    }
    if f & beamc_core::ssa::BS_FLAG_NATIVE != 0 {
        r |= binary::BS_FLAG_NATIVE;
    }
    if f & beamc_core::ssa::BS_FLAG_DEFAULT_SIZE != 0 {
        r |= binary::BS_FLAG_DEFAULT_SIZE;
    }
    r
}

/// Little-endian payload reader.
#[derive(Clone, Copy)]
struct Rd {
    p: *const u8,
    off: usize,
}

impl Rd {
    // Inline descriptor reads even in unoptimized builds. Construction primitives
    // stream these fields directly from the table.
    #[inline(always)]
    fn u32(&mut self) -> u32 {
        // SAFETY: `p + off` lies in the descriptor blob (4-byte fields, see `serialize_prim`).
        let v = unsafe { rd_u32(self.p.wrapping_add(self.off)) };
        self.off += 4;
        v
    }
    #[inline(always)]
    fn u64(&mut self) -> u64 {
        // SAFETY: as in `u32`.
        let q = self.p.wrapping_add(self.off);
        let v = unsafe { rd_u32(q) as u64 | (rd_u32(q.wrapping_add(4)) as u64) << 32 };
        self.off += 8;
        v
    }
    fn vec_u32(&mut self) -> Vec<u32> {
        let n = self.u32() as usize;
        (0..n).map(|_| self.u32()).collect()
    }
    /// Skips a length-prefixed byte string (see [`Rd::bytes`]).
    #[inline(always)]
    fn skip_bytes(&mut self) {
        let n = self.u32() as usize;
        self.off += (n + 3) & !3;
    }
    fn bytes(&mut self) -> &'static [u8] {
        let n = self.u32() as usize;
        let s = unsafe { core::slice::from_raw_parts(self.p.add(self.off), n) };
        self.off += n.next_multiple_of(4);
        s
    }
    /// An encoded `RecordRef` (`beamc_core::encode::put_record_ref`).
    fn record_ref(&mut self) -> RecordRef {
        let kind = self.u32();
        let m = Eterm::from_atom(self.u32());
        let n = Eterm::from_atom(self.u32());
        match kind {
            RECORD_REF_ANY => RecordRef::Any,
            RECORD_REF_LOCAL => RecordRef::Local(m, n),
            RECORD_REF_EXTERNAL => RecordRef::External(m, n),
            // The compiler writes only these kinds (`encode::put_record_ref`).
            _ => unreachable!("record reference kind {kind}"),
        }
    }
}

/// Little-endian `u32` at `q` (any alignment).
///
/// # Safety
/// `q..q + 4` must be readable.
#[inline(always)]
unsafe fn rd_u32(q: *const u8) -> u32 {
    // A byte array has alignment one, including when the descriptor is unaligned.
    u32::from_le_bytes(*q.cast::<[u8; 4]>())
}

/// `(opcode, payload reader)` of descriptor `desc`.
#[inline(always)]
fn descriptor(desc: u64) -> Option<(u32, Rd)> {
    let packed_raw = PACKED_PRIM_TABLE.load(Ordering::Acquire);
    if !packed_raw.is_null() {
        let packed_ptr = packed_raw as usize;
        let slot_idx = (desc as usize) & (PRIM_DESC_CACHE_SIZE - 1);
        if let Ok(Some(hit)) = PRIM_DESC_CACHE.try_with(|cache| {
            let entry = cache[slot_idx].get();
            if entry.packed_ptr == packed_ptr && entry.desc == desc {
                Some((
                    entry.op,
                    Rd {
                        p: entry.p,
                        off: entry.off,
                    },
                ))
            } else {
                None
            }
        }) {
            return Some(hit);
        }
        return descriptor_packed_slow(packed_raw, desc, slot_idx);
    }
    let t = PRIM_TABLE.load(Ordering::Acquire) as *const u8;
    if t.is_null() {
        return None;
    }
    // SAFETY: the header and entry table of `beamc_prim_table` are 4-byte fields.
    let count = unsafe { rd_u32(t.wrapping_add(offset_of!(TableHeader, count))) } as u64;
    if desc >= count {
        return None;
    }
    let entries = t.wrapping_add(size_of::<TableHeader>());
    let e = entries.wrapping_add(size_of::<PrimTableEntry>() * desc as usize);
    let (op, off) = unsafe {
        (
            rd_u32(e.wrapping_add(offset_of!(PrimTableEntry, opcode))),
            rd_u32(e.wrapping_add(offset_of!(PrimTableEntry, payload_offset))) as usize,
        )
    };
    let blob = entries.wrapping_add(size_of::<PrimTableEntry>() * count as usize);
    Some((op, Rd { p: blob, off }))
}

#[cold]
#[inline(never)]
fn descriptor_packed_slow(
    packed_raw: *mut PackedPrimTable,
    desc: u64,
    slot_idx: usize,
) -> Option<(u32, Rd)> {
    // SAFETY: installed with `'static` lifetime by `set_prim_table` (old tables are never freed).
    let packed = unsafe { &*packed_raw };
    if desc >= packed.count {
        return None;
    }
    let eb = (desc as usize) / PRIM_ENTRY_BLOCK_COUNT;
    let ei = (desc as usize) % PRIM_ENTRY_BLOCK_COUNT;
    let eblk = packed.entry_blocks.block(eb)?;
    let eoff = ei * size_of::<PrimTableEntry>();
    let op = u32::from_le_bytes(*eblk.get(eoff..eoff + 4)?.first_chunk()?);
    let payload_off = u32::from_le_bytes(*eblk.get(eoff + 4..eoff + 8)?.first_chunk()?);
    let rd = if packed.blob_blocks.len() == 0 {
        Rd {
            p: core::ptr::null(),
            off: 0,
        }
    } else {
        let bb = packed
            .blob_starts
            .partition_point(|&s| s <= payload_off)
            .checked_sub(1)?;
        let bblk = packed.blob_blocks.block(bb)?;
        let rel_off = payload_off.checked_sub(packed.blob_starts[bb])? as usize;
        Rd {
            p: bblk.as_ptr(),
            off: rel_off,
        }
    };
    let _ = PRIM_DESC_CACHE.try_with(|cache| {
        cache[slot_idx].set(PrimDescEntry {
            packed_ptr: packed_raw as usize,
            desc,
            op,
            p: rd.p,
            off: rd.off,
        });
    });
    Some((op, rd))
}

#[inline]
fn b(v: bool) -> u64 {
    v as u64
}

fn err(p: &mut Process, e: Exc) -> u64 {
    fail(p, e);
    0
}

fn err_tag(p: &mut Process, tag: Eterm, v: Eterm) -> u64 {
    let e = Exc::error2(p, tag, v);
    err(p, e)
}

fn ok1(p: &mut Process, t: Eterm) -> u64 {
    p.set_x(0, t);
    1
}

// ------------------------------------------------------------------------------------------
// Exceptions
// ------------------------------------------------------------------------------------------

fn class_atom(class: u64) -> Eterm {
    match class {
        abi::EXC_THROW => Eterm::from_atom(abi::ATOM_THROW),
        abi::EXC_EXIT => Eterm::from_atom(abi::ATOM_EXIT),
        _ => Eterm::from_atom(abi::ATOM_ERROR),
    }
}

fn class_of_atom(t: Eterm) -> Option<u64> {
    if t == Eterm::from_atom(abi::ATOM_THROW) {
        Some(abi::EXC_THROW)
    } else if t == Eterm::from_atom(abi::ATOM_EXIT) {
        Some(abi::EXC_EXIT)
    } else if t == Eterm::from_atom(abi::ATOM_ERROR) {
        Some(abi::EXC_ERROR)
    } else {
        None
    }
}

/// Stacktrace term of the pending exception (materialized from the raw return addresses).
fn current_stacktrace(p: &mut Process) -> Eterm {
    crate::exports::materialize_trace(p)
}

/// Raw stacktrace handed to compiled code: `{'$beamrt_raw_stacktrace', Class, Stacktrace}`,
/// where `Stacktrace` is the stacktrace list, or — when only return addresses were captured
/// — a binary of those addresses (native-endian `u64`s), symbolized by [`unpack_raw`] only if
/// the stacktrace is actually used (Track 9C: `try ... catch error:badarg -> ...` per k-mer
/// in knucleotide built and threw away a symbolized stacktrace every time).
fn raw_stacktrace(p: &mut Process, class: u64) -> Eterm {
    let t = Eterm(p.ctx.exc_trace);
    let st = if !t.is_nil() && t.is_list() {
        t
    } else {
        let mut bytes = [0u8; 8 * 64];
        let n = p.raw_trace.len().min(64);
        for (i, pc) in p.raw_trace[..n].iter().enumerate() {
            bytes[8 * i..8 * i + 8].copy_from_slice(&(*pc as u64).to_ne_bytes());
        }
        heap::make_binary(p, &bytes[..8 * n])
    };
    let ca = class_atom(class);
    // A failing BIF's frame waiting on top of the raw addresses travels with them.
    let pending = Eterm(p.ctx.exc_trace);
    if pending.is_tuple() && st.is_bitstring() {
        return heap::make_tuple(p, &[crate::atom!("$beamrt_raw_stacktrace"), ca, st, pending]);
    }
    heap::make_tuple(p, &[crate::atom!("$beamrt_raw_stacktrace"), ca, st])
}

/// The raw stacktrace tuple's parts: class, stacktrace or addresses, and a BIF frame on top.
fn raw_parts(raw: Eterm) -> Option<(Eterm, Eterm, Option<Eterm>)> {
    if !raw.is_tuple() {
        return None;
    }
    match *raw.tuple_elems() {
        [tag, class, st] if tag == crate::atom!("$beamrt_raw_stacktrace") => Some((class, st, None)),
        [tag, class, st, frame] if tag == crate::atom!("$beamrt_raw_stacktrace") => {
            Some((class, st, Some(frame)))
        }
        _ => None,
    }
}

/// `(class, stacktrace)` of a raw stacktrace (a plain stacktrace list means `error`).
fn unpack_raw(p: &mut Process, raw: Eterm) -> (u64, Eterm) {
    if let Some((class, st, frame)) = raw_parts(raw) {
        let class = class_of_atom(class).unwrap_or(abi::EXC_ERROR);
        if !st.is_bitstring() {
            return (class, st);
        }
        let pcs = raw_pcs(st);
        let Some(frame) = frame else {
            return (class, gc::build_stacktrace(p, &pcs));
        };
        let depth = crate::bif_apps::backtrace_depth();
        let rest = gc::build_stacktrace_limited(p, &pcs, depth.saturating_sub(1));
        return (class, heap::make_cons(p, frame, rest));
    }
    (abi::EXC_ERROR, if raw.is_list() { raw } else { Eterm::NIL })
}

/// The return addresses packed in a raw stacktrace (native-endian `u64`s).
fn raw_pcs(st: Eterm) -> Vec<usize> {
    let bytes = binary::borrow_or_pack(st);
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|c| u64::from_ne_bytes(*c) as usize)
        .collect()
}

fn re_raise_raw(p: &mut Process, class_override: Option<u64>, raw: Eterm, reason: Eterm) -> u64 {
    if let Some((class, st, frame)) = raw_parts(raw) {
        let class = class_override.unwrap_or_else(|| class_of_atom(class).unwrap_or(abi::EXC_ERROR));
        if st.is_bitstring() {
            let pcs = raw_pcs(st);
            p.raw_trace.clear();
            p.raw_trace.extend(pcs);
            record_exception(p, class, reason, ExcTrace::Raw);
            if let Some(frame) = frame {
                p.ctx.exc_trace = frame.0;
            }
            return 0;
        }
        return raise_with(p, class, reason, st);
    }
    let (c, st) = unpack_raw(p, raw);
    raise_with(p, class_override.unwrap_or(c), reason, st)
}

fn raise_with(p: &mut Process, class: u64, reason: Eterm, stack: Eterm) -> u64 {
    let trace = if stack.is_nil() {
        ExcTrace::Capture
    } else {
        ExcTrace::Built(stack)
    };
    record_exception(p, class, reason, trace);
    0
}

// ------------------------------------------------------------------------------------------
// Binary match contexts
// ------------------------------------------------------------------------------------------

fn is_match_ctx(t: Eterm) -> bool {
    t.is_match_ctx()
}

/// `(position, remaining)` of a match context.
fn mc_pos(mc: Eterm) -> (u64, u64) {
    (
        mc.word(SUB_BIN_OFFSET - 1) & !MATCH_CTX_FLAG,
        mc.word(SUB_BIN_SIZE - 1),
    )
}

fn mc_set(mc: Eterm, pos: u64, remaining: u64) {
    unsafe {
        *mc.boxed_ptr().add(SUB_BIN_SIZE) = remaining;
        *mc.boxed_ptr().add(SUB_BIN_OFFSET) = pos | MATCH_CTX_FLAG;
    }
}

/// Temporary `BsMatchState` view of a match context plus its underlying `off0`.
#[inline(always)]
fn mc_state_with_off0(mc: Eterm) -> (BsMatchState, u64) {
    let orig = mc.word_term(SUB_BIN_ORIG - 1);
    let (base, off0, _) = binary::parts(orig);
    let (pos, rem) = mc_pos(mc);
    (
        BsMatchState {
            bin: orig.0,
            base: crate::abi_slot::pack(base),
            offset: off0 + pos,
            end: off0 + pos + rem,
        },
        off0,
    )
}

/// Temporary `BsMatchState` view of a match context.
#[inline(always)]
fn mc_state(mc: Eterm) -> BsMatchState {
    mc_state_with_off0(mc).0
}

#[inline(always)]
fn mc_commit_with_off0(mc: Eterm, st: &BsMatchState, off0: u64) {
    mc_set(mc, st.offset - off0, st.end - st.offset);
}

fn start_match(p: &mut Process, bin: Eterm) -> Option<Eterm> {
    if is_match_ctx(bin) {
        return Some(bin);
    }
    if !bin.is_bitstring() {
        return None;
    }
    let (orig, pos) = binary::unwrap_root(bin);
    let size = binary::bit_size(bin);
    let mc = heap::make_sub_binary(p, orig, pos, size);
    unsafe { *mc.boxed_ptr().add(SUB_BIN_OFFSET) |= MATCH_CTX_FLAG };
    Some(mc)
}

/// Bits named by a `size` operand of an integer / float segment or a `bs_skip`: a
/// non-negative small integer. Anything else, the atom `all` included (only binary segments
/// take `all`, handled by their callers), fails the match, as in ERTS.
fn seg_bits(size: Eterm, unit: u32) -> Option<u64> {
    let s = size.as_small()?;
    if s < 0 {
        return None;
    }
    (s as u64).checked_mul(unit.max(1) as u64)
}

fn bs_get(p: &mut Process, kind: u32, unit: u32, flags: u32, args: &[Eterm]) -> Option<Eterm> {
    let mc = args[0];
    if !is_match_ctx(mc) {
        return None;
    }
    let (mut st, off0) = mc_state_with_off0(mc);
    let rem = st.remaining();
    if kind == BSK_INTEGER && flags == 0 {
        let n = seg_bits(*args.get(1)?, unit)?;
        if n <= rem && (st.offset & 7) == 0 && matches!(n, 8 | 16 | 32 | 64) {
            let ptr = unsafe { st.base().add((st.offset >> 3) as usize) };
            let val: u64 = unsafe {
                match n {
                    8 => *ptr as u64,
                    16 => u16::from_be(core::ptr::read_unaligned(ptr as *const u16)) as u64,
                    32 => u32::from_be(core::ptr::read_unaligned(ptr as *const u32)) as u64,
                    64 => u64::from_be(core::ptr::read_unaligned(ptr as *const u64)),
                    _ => unreachable!(),
                }
            };
            if n < 64 || val < (1u64 << 59) {
                st.offset += n;
                mc_commit_with_off0(mc, &st, off0);
                return Some(Eterm::small(val as i64));
            }
        }
        let r = binary::bs_match(p, &mut st, binary::BSM_GET_INTEGER, n, 0)?;
        mc_commit_with_off0(mc, &st, off0);
        return Some(r);
    }
    let fl = rt_flags(flags);
    let r = match kind {
        BSK_INTEGER => {
            let n = seg_bits(*args.get(1)?, unit)?;
            binary::bs_match(p, &mut st, binary::BSM_GET_INTEGER, n, fl)
        }
        BSK_FLOAT => {
            let n = seg_bits(*args.get(1)?, unit)?;
            binary::bs_match(p, &mut st, binary::BSM_GET_FLOAT, n, fl)
        }
        BSK_BINARY => {
            let size = *args.get(1)?;
            let n = if fl & binary::BS_FLAG_DEFAULT_SIZE != 0 {
                if unit > 1 && !rem.is_multiple_of(unit as u64) {
                    return None;
                }
                binary::BSM_SIZE_ALL
            } else {
                seg_bits(size, unit)?
            };
            binary::bs_match(p, &mut st, binary::BSM_GET_BINARY, n, fl)
        }
        BSK_UTF8 => binary::bs_match(p, &mut st, binary::BSM_GET_UTF8, 0, fl),
        BSK_UTF16 => binary::bs_match(p, &mut st, binary::BSM_GET_UTF16, 0, fl),
        BSK_UTF32 => binary::bs_match(p, &mut st, binary::BSM_GET_UTF32, 0, fl),
        _ => None,
    }?;
    mc_commit_with_off0(mc, &st, off0);
    Some(r)
}

/// `bs_skip`: advances the match context without extracting the segment. Integer and
/// binary segments (any size, e.g. `<<_:Skip/binary, ...>>` over megabytes) are an O(1)
/// position bump with no heap allocation; float and UTF segments still validate their
/// contents (small, bounded) through `bs_get`. `false` = no match (size negative, not a
/// small, too large or not a multiple of `unit` for `all`).
fn bs_skip(p: &mut Process, kind: u32, unit: u32, flags: u32, args: &[Eterm]) -> bool {
    let mc = args[0];
    if !is_match_ctx(mc) {
        return false;
    }
    let (pos, rem) = mc_pos(mc);
    let n = match kind {
        BSK_INTEGER => match args.get(1).and_then(|s| seg_bits(*s, unit)) {
            Some(n) => n,
            None => return false,
        },
        BSK_BINARY => match args.get(1) {
            Some(_) if flags & beamc_core::ssa::BS_FLAG_DEFAULT_SIZE != 0 => {
                if unit > 1 && !rem.is_multiple_of(unit as u64) {
                    return false;
                }
                rem
            }
            Some(&size) => match seg_bits(size, unit) {
                Some(n) => n,
                None => return false,
            },
            None => return false,
        },
        _ => return bs_get(p, kind, unit, flags, args).is_some(),
    };
    if n > rem {
        return false;
    }
    mc_set(mc, pos + n, rem - n);
    true
}

#[derive(Clone)]
struct BsInputs<'a> {
    proc: &'a Process,
    rd: Rd,
    nargs: usize,
    next_arg: usize,
    remaining: usize,
}

impl Iterator for BsInputs<'_> {
    type Item = Result<binary::RawSegment, crate::binary::BsError>;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        let kind = self.rd.u32();
        let unit = self.rd.u32();
        let flags = rt_flags(self.rd.u32());
        if kind == BSK_STRING {
            return Some(Ok(binary::RawSegment::Literal(self.rd.bytes(), unit)));
        }
        self.rd.skip_bytes();
        let i = self.next_arg;
        if i + 2 > self.nargs {
            return Some(Err(BadArg.into()));
        }
        self.next_arg = i + 2;
        let registers = &self.proc.ctx.x_regs;
        let (value, size) = if i + 1 < registers.len() {
            (Eterm(registers[i]), Eterm(registers[i + 1]))
        } else {
            (self.proc.x(i), self.proc.x(i + 1))
        };
        let raw_kind = kind;
        let (kind, size, flags) = match kind {
            // The appended-to binary is taken whole.
            BSK_APPEND | BSK_PRIVATE_APPEND => (
                binary::BS_BINARY,
                Eterm::from_atom(abi::ATOM_UNDEFINED),
                flags | binary::BS_FLAG_DEFAULT_SIZE,
            ),
            BSK_INTEGER => (binary::BS_INTEGER, size, flags),
            BSK_FLOAT => (binary::BS_FLOAT, size, flags),
            BSK_BINARY => (binary::BS_BINARY, size, flags),
            BSK_UTF8 => (binary::BS_UTF8, size, flags),
            BSK_UTF16 => (binary::BS_UTF16, size, flags),
            BSK_UTF32 => (binary::BS_UTF32, size, flags),
            _ => return Some(Err(BadArg.into())),
        };
        let seg = BsSegment {
            kind,
            flags,
            value: value.0,
            size: size.0,
            unit,
            _pad: 0,
        };
        Some(Ok(match raw_kind {
            BSK_APPEND | BSK_PRIVATE_APPEND => binary::RawSegment::Append(seg),
            _ => binary::RawSegment::Term(seg),
        }))
    }
}

fn bs_create(p: &mut Process, mut rd: Rd, nargs: usize) -> Result<Eterm, Exc> {
    let _unit = rd.u32();
    let remaining = rd.u32() as usize;
    if remaining > 0 {
        if let Some(t) = bs_create_small_aligned(p, rd, nargs, remaining) {
            return Ok(t);
        }
    }
    // Read the descriptors and registers while the process heap is unchanged.
    let inputs = BsInputs {
        proc: p,
        rd,
        nargs,
        next_arg: 0,
        remaining,
    };
    let output = binary::bs_prepare(inputs).map_err(|e| match e {
        binary::BsError::SystemLimit => Exc::system_limit(),
        binary::BsError::BadArg => Exc::badarg(),
    })?;
    Ok(output.finish(p))
}

/// Stack-buffered fast path for non-append byte-aligned binary construction (up to 128 bytes)
/// avoiding `BitWriter`'s heap `Vec` allocation for common AMQP/HTTP/protocol headers.
/// Bails out (`None`) on any append, unaligned, non-small, exotic flag, or error case so
/// `binary::bs_prepare` handles the full semantics and exact `badarg` diagnostics.
fn bs_create_small_aligned(
    p: &mut Process,
    mut rd: Rd,
    nargs: usize,
    remaining: usize,
) -> Option<Eterm> {
    let mut buf = [0u8; 128];
    let mut len = 0usize;
    let mut next_arg = 0usize;
    let registers = &p.ctx.x_regs;
    for _ in 0..remaining {
        let kind = rd.u32();
        let unit = rd.u32().max(1) as u64;
        let flags = rd.u32();
        if kind == BSK_STRING {
            let bytes = rd.bytes();
            let bits = (bytes.len() as u64).checked_mul(8)?;
            if bits % unit != 0 || len + bytes.len() > buf.len() {
                return None;
            }
            buf[len..len + bytes.len()].copy_from_slice(bytes);
            len += bytes.len();
            continue;
        }
        // Only the default-size mark is handled here (whole binaries).
        if flags & !beamc_core::ssa::BS_FLAG_DEFAULT_SIZE != 0 {
            return None;
        }
        let default_size = flags & beamc_core::ssa::BS_FLAG_DEFAULT_SIZE != 0;
        rd.skip_bytes();
        if next_arg + 2 > nargs {
            return None;
        }
        let (val, size) = if next_arg + 1 < registers.len() {
            (Eterm(registers[next_arg]), Eterm(registers[next_arg + 1]))
        } else {
            (p.x(next_arg), p.x(next_arg + 1))
        };
        next_arg += 2;
        match kind {
            BSK_INTEGER => {
                let s = size.as_small()?;
                if s < 0 {
                    return None;
                }
                let bits = (s as u64).checked_mul(unit)?;
                let v = val.as_small()? as u64;
                match bits {
                    0 => {}
                    8 => {
                        if len + 1 > buf.len() {
                            return None;
                        }
                        buf[len] = v as u8;
                        len += 1;
                    }
                    16 => {
                        if len + 2 > buf.len() {
                            return None;
                        }
                        buf[len..len + 2].copy_from_slice(&(v as u16).to_be_bytes());
                        len += 2;
                    }
                    32 => {
                        if len + 4 > buf.len() {
                            return None;
                        }
                        buf[len..len + 4].copy_from_slice(&(v as u32).to_be_bytes());
                        len += 4;
                    }
                    64 => {
                        if len + 8 > buf.len() {
                            return None;
                        }
                        buf[len..len + 8].copy_from_slice(&v.to_be_bytes());
                        len += 8;
                    }
                    _ => return None,
                }
            }
            BSK_BINARY => {
                if !val.is_bitstring() {
                    return None;
                }
                let (ptr, bit_off, bit_len) = binary::parts(val);
                if (bit_off & 7) != 0 {
                    return None;
                }
                let want_bits = if default_size {
                    if (bit_len & 7) != 0 || bit_len % unit != 0 {
                        return None;
                    }
                    bit_len
                } else {
                    let s = size.as_small()?;
                    if s < 0 {
                        return None;
                    }
                    let wb = (s as u64).checked_mul(unit)?;
                    if (wb & 7) != 0 || wb > bit_len {
                        return None;
                    }
                    wb
                };
                let nbytes = (want_bits >> 3) as usize;
                if len + nbytes > buf.len() {
                    return None;
                }
                if nbytes > 0 {
                    unsafe {
                        core::ptr::copy_nonoverlapping(
                            ptr.add((bit_off >> 3) as usize),
                            buf.as_mut_ptr().add(len),
                            nbytes,
                        );
                    }
                    len += nbytes;
                }
            }
            _ => return None,
        }
    }
    Some(heap::make_binary(p, &buf[..len]))
}

// ------------------------------------------------------------------------------------------
// Records
// ------------------------------------------------------------------------------------------

/// How an instruction names the record it expects (OTP 29.1.2 local and external forms).
#[derive(Clone, Copy)]
enum RecordRef {
    /// `'_'`.
    Any,
    /// A bare name in its defining module: field access matches by name only, whatever the
    /// module or `is_exported`; creation takes that module's declaration.
    Local(Eterm, Eterm),
    /// `{Module, Name}`: both must match and the record be exported.
    External(Eterm, Eterm),
}

/// `get_record_field`'s record check: `erl_get_local_record_field` for `Any`/`Local`,
/// `erl_get_record_field` for `External` (OTP 29.1.2 `erl_record.c`).
fn record_field_access(rec: Eterm, r: RecordRef) -> bool {
    rec.is_record()
        && match r {
            RecordRef::Any => true,
            RecordRef::Local(_, n) => record::name(rec) == n,
            RecordRef::External(m, n) => {
                record::module(rec) == m && record::name(rec) == n && record::exported(rec)
            }
        }
}

fn badrecord(p: &mut Process, v: Eterm) -> u64 {
    err_tag(p, Eterm::from_atom(abi::ATOM_BADRECORD), v)
}

fn badfield(p: &mut Process, rec: Eterm, f: Eterm) -> u64 {
    record_field_error(
        p,
        crate::atom!("badfield"),
        record::module(rec),
        record::name(rec),
        f,
    )
}

fn record_field_error(
    p: &mut Process,
    reason: Eterm,
    module: Eterm,
    name: Eterm,
    field: Eterm,
) -> u64 {
    let mn = heap::make_tuple(p, &[module, name]);
    let inner = heap::make_tuple(p, &[mn, field]);
    err_tag(p, reason, inner)
}

/// `put_record`: creation by a local name (`erl_create_local_native_record`, the defining
/// module's own declaration, any `is_exported`) or by `{M, N}` (`erl_create_native_record`,
/// exported declarations only, else `{badrecord, {M, N}}`); the update form ignores the id
/// (`erl_update_native_record`).
fn put_record(p: &mut Process, rd: &mut Rd, args: &[Eterm]) -> u64 {
    let r = rd.record_ref();
    let create = rd.u32() != 0;
    let keys = rd.vec_u32();
    if create {
        let d = match r {
            RecordRef::Local(m, n) => record::declaration(m, n),
            RecordRef::External(m, n) => {
                record::declaration(m, n).filter(|d| d.exported && crate::program::is_open(d.island))
            }
            RecordRef::Any => None,
        };
        let Some(d) = d else {
            let id = match r {
                RecordRef::External(m, n) => heap::make_tuple(p, &[m, n]),
                RecordRef::Local(_, n) => n,
                RecordRef::Any => crate::atom!("_"),
            };
            return badrecord(p, id);
        };
        let mut vals = d.defaults.clone();
        for (&key, &value) in keys.iter().zip(args) {
            let field = Eterm::from_atom(key);
            let Some(index) = d.field_index(field) else {
                return record_field_error(p, crate::atom!("badfield"), d.module, d.name, field);
            };
            vals[index] = Some(value);
        }
        let mut values = Vec::with_capacity(vals.len());
        for (&field, value) in d.fields.iter().zip(vals) {
            let Some(value) = value else {
                return record_field_error(p, crate::atom!("novalue"), d.module, d.name, field);
            };
            values.push(value);
        }
        let rec = record::make_declared(p, d, &values);
        return ok1(p, rec);
    }
    let src = args[0];
    if !src.is_record() {
        return badrecord(p, src);
    }
    let ups: Vec<(Eterm, Eterm)> = keys
        .iter()
        .zip(&args[1..])
        .map(|(k, v)| (Eterm::from_atom(*k), *v))
        .collect();
    match record::update(p, src, &ups) {
        Ok(t) => ok1(p, t),
        Err(record::RecordError::BadField(f)) => badfield(p, src, f),
        Err(record::RecordError::BadRecord) => badrecord(p, src),
    }
}

// ------------------------------------------------------------------------------------------
// Dispatcher
// ------------------------------------------------------------------------------------------

fn type_test(code: u32, v: Eterm) -> bool {
    use beamc_core::ssa::TypeTest as T;
    match beamc_core::ssa::type_test_from_code(code) {
        Some(T::Integer) => v.is_integer(),
        Some(T::Float) => v.is_float(),
        Some(T::Number) => v.is_number(),
        Some(T::Atom) => v.is_atom(),
        Some(T::Pid) => v.is_pid(),
        Some(T::Reference) => v.is_ref(),
        Some(T::Port) => v.is_port(),
        Some(T::Nil) => v.is_nil(),
        Some(T::Binary) => v.is_binary() && !is_match_ctx(v),
        Some(T::Bitstring) => v.is_bitstring() && !is_match_ctx(v),
        Some(T::List) => v.is_list(),
        Some(T::NonEmptyList) => v.is_cons(),
        Some(T::Tuple) => v.is_tuple(),
        Some(T::Map) => v.is_map(),
        Some(T::Function) => v.is_fun(),
        Some(T::Boolean) => v.is_boolean(),
        Some(T::AnyNativeRecord) => v.is_record(),
        None => false,
    }
}

/// Leaf type test for Wasm code, with no process context or GC.
#[cfg(target_arch = "wasm32")]
#[no_mangle]
pub extern "C" fn beamrt_wasm_type_test(code: u32, term: u64) -> u64 {
    u64::from(type_test(code, Eterm(term)))
}

fn f64_of(t: Eterm) -> Option<f64> {
    if t.is_float() {
        Some(t.float_value())
    } else if t.is_integer() {
        crate::bignum::to_f64(t)
    } else {
        None
    }
}

/// Operands held on the stack by `dispatch` (`abi::CTX_X_REG_COUNT`: every operand that
/// arrives in a hardware-mirrored x register).
const INLINE_ARGS: usize = abi::CTX_X_REG_COUNT;

/// `FloatArith(op)`: `x0 = x0 <op> x1` on raw IEEE-754 bits; `badarith` on a non-finite result
/// (OTP: `1.0 / 0.0`, overflow to infinity and NaN all raise).
#[inline]
fn float_arith(p: &mut Process, op: u32) -> u64 {
    use beamc_core::ssa::FloatOp as F;
    let x = f64::from_bits(p.ctx.x_regs[0]);
    let y = f64::from_bits(p.ctx.x_regs[1]);
    let r = match beamc_core::ssa::float_op_from_code(op) {
        Some(F::Add) => x + y,
        Some(F::Sub) => x - y,
        Some(F::Mul) => x * y,
        Some(F::Div) => x / y,
        Some(F::Neg | F::Sqrt) | None => -x,
    };
    if !r.is_finite() {
        return err(p, Exc::badarith());
    }
    p.ctx.x_regs[0] = r.to_bits();
    1
}

/// `FloatUnbox`: boxed float term in `x0` → its bits; `badarith` on anything else.
#[inline]
fn float_unbox(p: &mut Process) -> u64 {
    let t = Eterm(p.ctx.x_regs[0]);
    if !t.is_float() {
        return err(p, Exc::badarith());
    }
    p.ctx.x_regs[0] = t.float_value().to_bits();
    1
}

/// `FloatBox`: bits in `x0` → a fresh boxed float.
#[inline]
fn float_box(p: &mut Process) -> u64 {
    // The operand is raw bits and the allocation will produce the tagged result.
    let f = f64::from_bits(core::mem::replace(&mut p.ctx.x_regs[0], Eterm::NIL.0));
    p.live_x = 0;
    let t = heap::make_float(p, f);
    ok1(p, t)
}

/// `FloatFromTerm` (`fconv`): number in `x0` → float bits; `badarith` on a non-number.
#[inline]
fn float_from_term(p: &mut Process) -> u64 {
    match f64_of(Eterm(p.ctx.x_regs[0])) {
        Some(f) => {
            p.ctx.x_regs[0] = f.to_bits();
            1
        }
        None => err(p, Exc::badarith()),
    }
}

fn match_failure(p: &mut Process, branch_only: bool, tag: u32, value: Eterm) -> u64 {
    if branch_only {
        0
    } else {
        err_tag(p, Eterm::from_atom(tag), value)
    }
}

#[inline(never)]
fn map_get_elements_many(p: &mut Process, m: Eterm, nargs: usize, branch_only: bool) -> u64 {
    let count = nargs.saturating_sub(1);
    if count > abi::CTX_X_REG_COUNT {
        return err(p, Exc::badarg());
    }
    let mut vals = [core::mem::MaybeUninit::<Eterm>::uninit(); abi::CTX_X_REG_COUNT];
    let flat = map::flat_parts(m);
    for (i, out) in vals[..count].iter_mut().enumerate() {
        let key = p.x(i + 1);
        let value = if let Some((keys, values)) = flat {
            map::flat_get(keys, values, key)
        } else {
            map::hamt_get(m, key)
        };
        match value {
            Some(v) => {
                out.write(v);
            }
            None => return match_failure(p, branch_only, abi::ATOM_BADKEY, key),
        }
    }
    for (i, v) in vals[..count].iter().enumerate() {
        p.set_x(i, unsafe { v.assume_init() });
    }
    1
}

fn map_get_elements(p: &mut Process, nargs: usize, branch_only: bool) -> u64 {
    let m = p.x(0);
    if !m.is_map() {
        return match_failure(p, branch_only, abi::ATOM_BADMAP, m);
    }
    if nargs == 2 {
        let key = p.x(1);
        return match map::get(m, key) {
            Some(v) => ok1(p, v),
            None => match_failure(p, branch_only, abi::ATOM_BADKEY, key),
        };
    }
    map_get_elements_many(p, m, nargs, branch_only)
}

#[inline(never)]
fn map_put_many(p: &mut Process, m: Eterm, nargs: usize, exact: bool) -> u64 {
    let n = nargs.min(abi::CTX_X_MAX_ARGS).saturating_sub(1) / 2;
    let mut pairs = [core::mem::MaybeUninit::uninit(); (abi::CTX_X_MAX_ARGS - 1) / 2];
    for (i, slot) in pairs[..n].iter_mut().enumerate() {
        slot.write((p.x(2 * i + 1), p.x(2 * i + 2)));
    }
    // The descriptor's operand count bounds n, and every slot in 0..n was initialized.
    let pairs = unsafe { core::slice::from_raw_parts(pairs.as_ptr().cast(), n) };
    match map::put_many(p, m, pairs, exact) {
        Ok(m) => ok1(p, m),
        Err(key) => err_tag(p, Eterm::from_atom(abi::ATOM_BADKEY), key),
    }
}

fn map_put(p: &mut Process, nargs: usize, exact: bool) -> u64 {
    let m = if nargs == 0 { Eterm::NIL } else { p.x(0) };
    if !m.is_map() {
        return err_tag(p, Eterm::from_atom(abi::ATOM_BADMAP), m);
    }
    if nargs == 3 {
        let k = p.x(1);
        let v = p.x(2);
        return if !exact {
            let out = map::put(p, m, k, v);
            ok1(p, out)
        } else {
            match map::put_exact1(p, m, k, v) {
                Ok(out) => ok1(p, out),
                Err(key) => err_tag(p, Eterm::from_atom(abi::ATOM_BADKEY), key),
            }
        };
    }
    map_put_many(p, m, nargs, exact)
}

#[inline]
fn has_map_fields(p: &Process, nargs: usize) -> u64 {
    let m = if nargs == 0 { Eterm::NIL } else { p.x(0) };
    if !m.is_map() {
        return 0;
    }
    let n = nargs.min(abi::CTX_X_MAX_ARGS);
    if let Some((keys, values)) = map::flat_parts(m) {
        for i in 1..n {
            if map::flat_get(keys, values, p.x(i)).is_none() {
                return 0;
            }
        }
    } else {
        for i in 1..n {
            if map::hamt_get(m, p.x(i)).is_none() {
                return 0;
            }
        }
    }
    1
}

#[inline]
fn update_record(p: &mut Process, mut rd: Rd, nargs: usize) -> u64 {
    let size = rd.u32() as usize;
    let _inplace = rd.u32();
    let count = rd.u32() as usize;
    let t = if nargs == 0 { Eterm::NIL } else { p.x(0) };
    if !t.is_tuple() || t.arity() != size {
        return err(p, Exc::badarg());
    }
    if let Err(e) = crate::bif::tuple_room(p, size) {
        return err(p, e);
    }
    let r = heap::make_tuple(p, t.tuple_elems());
    let ptr = r.boxed_ptr();
    for k in 0..count {
        let index = rd.u32() as usize;
        if index < size {
            let val = if 1 + k < nargs { p.x(1 + k) } else { Eterm::NIL };
            // The copy is freshly allocated, and this slot is within its payload.
            unsafe { *ptr.add(1 + index) = val.0 };
        }
    }
    ok1(p, r)
}

#[inline]
fn bs_match_string_fast(p: &Process, mut rd: Rd, nargs: usize) -> u64 {
    let bits = rd.u64();
    let bytes = rd.bytes();
    let mc = if nargs == 0 { Eterm::NIL } else { p.x(0) };
    if !is_match_ctx(mc) {
        return 0;
    }
    let st = mc_state(mc);
    if st.remaining() < bits {
        return 0;
    }
    if (st.offset & 7) == 0 && (bits & 7) == 0 {
        let start = (st.offset >> 3) as usize;
        let len = (bits >> 3) as usize;
        // SAFETY: `st.remaining() >= bits` guarantees `st.base[start..start + len]` is readable.
        let slice = unsafe { core::slice::from_raw_parts(st.base().add(start), len) };
        if slice != &bytes[..len] {
            return 0;
        }
    } else {
        let mut i = 0u64;
        while i < bits {
            let n = (bits - i).min(8) as u32;
            let have = binary::read_bits(st.base(), st.offset + i, n);
            let want = (bytes[(i / 8) as usize] as u64) >> (8 - n);
            if have != want {
                return 0;
            }
            i += 8;
        }
    }
    let (pos, rem) = mc_pos(mc);
    mc_set(mc, pos + bits, rem - bits);
    1
}

#[inline]
fn bs_equal_fast(p: &Process, mut rd: Rd, nargs: usize) -> u64 {
    let bits = rd.u32();
    let value = rd.u64();
    let mc = if nargs == 0 { Eterm::NIL } else { p.x(0) };
    if !is_match_ctx(mc) || bits > 64 {
        return 0;
    }
    let st = mc_state(mc);
    if st.remaining() < bits as u64 {
        return 0;
    }
    let have = if (st.offset & 7) == 0 {
        let off = (st.offset >> 3) as usize;
        // SAFETY: `st.remaining() >= bits` guarantees `bits / 8` bytes at `st.base + off` are readable.
        unsafe {
            let ptr = st.base().add(off);
            match bits {
                8 => *ptr as u64,
                16 => u16::from_be_bytes(ptr.cast::<[u8; 2]>().read_unaligned()) as u64,
                32 => u32::from_be_bytes(ptr.cast::<[u8; 4]>().read_unaligned()) as u64,
                64 => u64::from_be_bytes(ptr.cast::<[u8; 8]>().read_unaligned()),
                _ => binary::read_bits(st.base(), st.offset, bits),
            }
        }
    } else {
        binary::read_bits(st.base(), st.offset, bits)
    };
    if have != value {
        return 0;
    }
    let (pos, rem) = mc_pos(mc);
    mc_set(mc, pos + bits as u64, rem - bits as u64);
    1
}

fn dispatch(p: &mut Process, op: u32, mut rd: Rd, nargs: usize, branch_only: bool) -> u64 {
    let x = |p: &Process, i: usize| if i < nargs { p.x(i) } else { Eterm::NIL };
    // Hot primitives read operands straight from `x_regs` without zero-initializing
    // or copying an inline operand buffer on the stack.
    match op {
        OP_MAP_GET_ELEMENTS => return map_get_elements(p, nargs, branch_only),
        OP_MAP_PUT_ASSOC | OP_MAP_PUT_EXACT => return map_put(p, nargs, op == OP_MAP_PUT_EXACT),
        OP_HAS_MAP_FIELDS => return has_map_fields(p, nargs),
        OP_UPDATE_RECORD => return update_record(p, rd, nargs),
        OP_BS_EQUAL => return bs_equal_fast(p, rd, nargs),
        OP_BS_MATCH_STRING => return bs_match_string_fast(p, rd, nargs),
        OP_BS_GET => {
            let kind = rd.u32();
            let unit = rd.u32();
            let flags = rd.u32();
            let a0 = x(p, 0);
            let args = [a0, x(p, 1)];
            return match bs_get(p, kind, unit, flags, &args[..nargs.min(2)]) {
                Some(v) => ok1(p, v),
                None => match_failure(p, branch_only, abi::ATOM_BADMATCH, a0),
            };
        }
        OP_BS_CREATE_BIN => {
            return match bs_create(p, rd, nargs) {
                Ok(t) => ok1(p, t),
                Err(e) => err(p, e),
            };
        }
        OP_TYPE_TEST => return b(type_test(rd.u32(), x(p, 0))),
        OP_TEST_ARITY => {
            let n = rd.u32() as usize;
            let t = x(p, 0);
            return b(t.is_tuple() && t.arity() == n);
        }
        OP_IS_TAGGED_TUPLE => {
            let n = rd.u32() as usize;
            let tag = Eterm::from_atom(rd.u32());
            let t = x(p, 0);
            return b(t.is_tuple() && t.arity() == n && n > 0 && t.word_term(0) == tag);
        }
        OP_CMP => {
            use beamc_core::ssa::CmpOp as C;
            let (a0, a1) = (x(p, 0), x(p, 1));
            return b(match beamc_core::ssa::cmp_op_from_code(rd.u32()) {
                Some(C::EqExact) => term::eq_exact(a0, a1),
                Some(C::NeExact) => !term::eq_exact(a0, a1),
                Some(C::Eq) => term::eq(a0, a1),
                Some(C::Ne) => !term::eq(a0, a1),
                Some(C::Lt) => term::cmp(a0, a1) == core::cmp::Ordering::Less,
                Some(C::Ge) | None => term::cmp(a0, a1) != core::cmp::Ordering::Less,
            });
        }
        OP_TUPLE_SET_ELEMENT => {
            let idx = rd.u32() as usize;
            let t = x(p, 0);
            if !t.is_tuple() || idx >= t.arity() {
                return err(p, Exc::badarg());
            }
            if let Err(e) = crate::bif::tuple_room(p, t.arity()) {
                return err(p, e);
            }
            let r = heap::copy_tuple_with(p, t, Some((idx, x(p, 1))), None);
            return ok1(p, r);
        }
        OP_GET_RECORD_FIELD => {
            let rr = rd.record_ref();
            let f = Eterm::from_atom(rd.u32());
            let r = x(p, 0);
            if !record_field_access(r, rr) {
                return badrecord(p, r);
            }
            return match record::get(r, f) {
                Ok(v) => ok1(p, v),
                Err(_) => badfield(p, r, f),
            };
        }
        OP_CHECK_TIMEOUT => {
            let t = x(p, 0);
            let ok = t == crate::atom!("infinity")
                || t.as_small().is_some_and(|v| (0..=0xFFFF_FFFF).contains(&v));
            if ok {
                return 1;
            }
            // The scan ends here: the next `receive` starts from the first message.
            p.mbox.reset();
            return err(p, Exc::error(crate::atom!("timeout_value")));
        }
        OP_RECV_TIMEOUT => {
            recv_timeout(p);
            return 1;
        }
        OP_RECV_MARKER_RESERVE => {
            crate::scheduler::fetch_signals(p);
            if p.pending_exit.is_some() {
                return crate::scheduler::exit_helper(p);
            }
            let m = Eterm::small(p.mbox.marker_reserve() as i64);
            return ok1(p, m);
        }
        OP_RECV_MARKER_BIND => {
            let (m, r) = (x(p, 0), x(p, 1));
            if r.is_local_ref() && m.is_small() {
                p.mbox.marker_bind(m.small_value() as u64, r.word(0));
            }
            return 1;
        }
        OP_RECV_MARKER_USE => {
            let r = x(p, 0);
            if r.is_local_ref() {
                p.mbox.marker_use(r.word(0));
            }
            return 1;
        }
        OP_RECV_MARKER_CLEAR => {
            let r = x(p, 0);
            if r.is_local_ref() {
                p.mbox.marker_clear(r.word(0));
            }
            return 1;
        }
        OP_BS_START_MATCH => {
            let v = x(p, 0);
            return match start_match(p, v) {
                Some(mc) => ok1(p, mc),
                None => match_failure(p, branch_only, abi::ATOM_BADMATCH, v),
            };
        }
        OP_BS_GET_POSITION => {
            let mc = x(p, 0);
            if !is_match_ctx(mc) {
                return err(p, Exc::badarg());
            }
            let pos = Eterm::small(mc_pos(mc).0 as i64);
            return ok1(p, pos);
        }
        OP_BS_SET_POSITION => {
            let (mc, pos) = (x(p, 0), x(p, 1));
            if !is_match_ctx(mc) || !pos.is_small() {
                return err(p, Exc::badarg());
            }
            let (cur, rem) = mc_pos(mc);
            let end = cur + rem;
            let np = (pos.small_value() as u64).min(end);
            mc_set(mc, np, end - np);
            return 1;
        }
        OP_BS_GET_TAIL => {
            let mc = x(p, 0);
            if !is_match_ctx(mc) {
                return err(p, Exc::badarg());
            }
            let mut st = mc_state(mc);
            return match binary::bs_match(p, &mut st, binary::BSM_GET_TAIL, 0, 0) {
                Some(t) => ok1(p, t),
                None => err(p, Exc::badarg()),
            };
        }
        OP_BS_TEST_TAIL => {
            let bits = rd.u64();
            let mc = x(p, 0);
            return b(is_match_ctx(mc) && mc_pos(mc).1 == bits);
        }
        OP_BS_TEST_UNIT => {
            let unit = rd.u32().max(1) as u64;
            let mc = x(p, 0);
            return b(is_match_ctx(mc) && mc_pos(mc).1.is_multiple_of(unit));
        }
        OP_BS_ENSURE_AT_LEAST => {
            let bits = rd.u64();
            let unit = rd.u32().max(1) as u64;
            let mc = x(p, 0);
            return b(is_match_ctx(mc) && {
                let rem = mc_pos(mc).1;
                rem >= bits && (rem - bits).is_multiple_of(unit)
            });
        }
        OP_BS_ENSURE_EXACTLY => {
            let bits = rd.u64();
            let mc = x(p, 0);
            return b(is_match_ctx(mc) && mc_pos(mc).1 == bits);
        }
        OP_FLOAT_ARITH => return float_arith(p, rd.u32()),
        OP_FLOAT_UNBOX => return float_unbox(p),
        OP_FLOAT_BOX => return float_box(p),
        OP_FLOAT_FROM_TERM => return float_from_term(p),
        OP_NIF_START if nargs == 3 => return b(nif_loaded(p, x(p, 0), x(p, 1), x(p, 2))),
        OP_NIF_START => return 1,
        _ => {}
    }
    dispatch_cold(p, op, rd, nargs, branch_only)
}

#[inline(never)]
fn dispatch_cold(p: &mut Process, op: u32, mut rd: Rd, nargs: usize, branch_only: bool) -> u64 {
    // Operands copied out of the process (the handlers below mutate `p`). Allocation-free for
    // up to `INLINE_ARGS` operands (every fixed-arity primitive); only long variadic operand
    // lists (such as record construction) spill to a `Vec`.
    let n = nargs.min(abi::CTX_X_MAX_ARGS);
    let mut inline = [core::mem::MaybeUninit::<Eterm>::uninit(); INLINE_ARGS];
    let spilled: Vec<Eterm>;
    let args: &[Eterm] = if n <= INLINE_ARGS {
        // `n <= CTX_X_REG_COUNT`: straight from `x_regs` (index loop: hot in debug builds too).
        let mut i = 0;
        while i < n {
            inline[i].write(Eterm(p.ctx.x_regs[i]));
            i += 1;
        }
        // SAFETY: `inline[..n]` was just initialized.
        unsafe { core::slice::from_raw_parts(inline.as_ptr().cast(), n) }
    } else {
        spilled = (0..n).map(|i| p.x(i)).collect();
        &spilled
    };
    let a = |i: usize| args.get(i).copied().unwrap_or(Eterm::NIL);
    match op {
        OP_IS_FUNCTION_ARITY => b(crate::bif::has_arity(a(0), a(1))),
        OP_IS_NATIVE_RECORD => {
            let m = Eterm::from_atom(rd.u32());
            let n = Eterm::from_atom(rd.u32());
            let r = a(0);
            b(r.is_record() && record::module(r) == m && record::name(r) == n)
        }
        OP_IS_RECORD_ACCESSIBLE => {
            // `external`: exported records only; otherwise also the instruction's own module's
            // (OTP 29.1.2 `emu/ops.tab` `is_record_accessible`, `erl_record.c:452-468`).
            let kind = rd.u32();
            let m = Eterm::from_atom(rd.u32());
            let r = a(0);
            b(r.is_record()
                && (record::exported(r) || (kind == RECORD_SCOPE_MODULE && record::module(r) == m)))
        }
        OP_PUT_RECORD => put_record(p, &mut rd, args),
        OP_GET_RECORD_ELEMENTS => {
            let keys = rd.vec_u32();
            let r = a(0);
            if !r.is_record() {
                return badrecord(p, r);
            }
            let mut vals = Vec::with_capacity(keys.len());
            for k in &keys {
                match record::get(r, Eterm::from_atom(*k)) {
                    Ok(v) => vals.push(v),
                    Err(_) => return badfield(p, r, Eterm::from_atom(*k)),
                }
            }
            for (i, v) in vals.into_iter().enumerate() {
                p.set_x(i, v);
            }
            1
        }
        OP_GET_EXCEPTION => {
            let class = p.ctx.exc_class;
            let reason = Eterm(p.ctx.exc_reason);
            let raw = raw_stacktrace(p, class);
            p.set_x(0, class_atom(class));
            p.set_x(1, reason);
            p.set_x(2, raw);
            p.ctx.exc_class = abi::EXC_NONE;
            1
        }
        OP_CATCH_VALUE => {
            let class = p.ctx.exc_class;
            let reason = Eterm(p.ctx.exc_reason);
            let v = match class {
                abi::EXC_THROW => reason,
                abi::EXC_EXIT => heap::make_tuple(p, &[crate::atom!("EXIT"), reason]),
                _ => {
                    let st = current_stacktrace(p);
                    let inner = heap::make_tuple(p, &[reason, st]);
                    heap::make_tuple(p, &[crate::atom!("EXIT"), inner])
                }
            };
            p.ctx.exc_class = abi::EXC_NONE;
            ok1(p, v)
        }
        OP_BUILD_STACKTRACE => {
            let (_, st) = unpack_raw(p, a(0));
            ok1(p, st)
        }
        OP_RAW_RAISE => match class_of_atom(a(0)) {
            Some(c) => re_raise_raw(p, Some(c), a(2), a(1)),
            None => ok1(p, Eterm::from_atom(abi::ATOM_BADARG)),
        },
        OP_RE_RAISE => re_raise_raw(p, None, a(0), a(1)),
        OP_RAISE => {
            let class = rd.u64();
            raise_with(p, class, a(0), Eterm::NIL)
        }
        OP_BS_SKIP => {
            let kind = rd.u32();
            let unit = rd.u32();
            let flags = rd.u32();
            if bs_skip(p, kind, unit, flags, args) {
                1
            } else {
                match_failure(p, branch_only, abi::ATOM_BADMATCH, a(0))
            }
        }
        OP_BS_INIT_WRITABLE => {
            let t = heap::make_binary(p, &[]);
            ok1(p, t)
        }
        _ => err(p, Exc::badarg()),
    }
}

/// Is a NIF loaded for `M:F/Arity` (the `nif_start` check of a `-nifs` stub)?
fn nif_loaded(p: &Process, m: Eterm, f: Eterm, arity: Eterm) -> bool {
    match arity.as_small() {
        Some(n) if m.is_atom() && f.is_atom() && (0..=255).contains(&n) => {
            crate::nif::lookup_export_in(p.nif_modules(), m.atom_id(), f.atom_id(), n as u32).is_some()
        }
        _ => false,
    }
}

#[inline]
fn recv_timeout(p: &mut Process) {
    crate::scheduler::disarm_recv_timer(p);
    p.mbox.reset();
}

/// The primitives that may create an off-heap binary: a collection the process asked for runs
/// before them (`gc::collect_wanted_at_call`). Their operands are all tagged terms.
/// `bs_create_bin` (and `bs_append` / `bs_private_append`, which it carries), and the raw
/// stacktrace binary of an exception, which is a refc binary when it has more than 8 return
/// addresses (over 64 bytes; at most 512). `bs_init_writable` creates an empty binary, which
/// is always on the heap.
const fn may_create_offheap_binary(op: u32) -> bool {
    beamc_core::ssa::prim_opcode_may_collect(op)
}

/// Replaces the first element of the tuple as `set_tuple_element` does, or `update_record`.
#[cfg(test)]
pub(crate) fn replace_first(p: &mut Process, op: u32, tuple: Eterm, value: Eterm) -> bool {
    p.set_x(0, tuple);
    p.set_x(1, value);
    let fields = [tuple.arity() as u32, 0, 1, 0];
    let fields = if op == OP_UPDATE_RECORD { &fields[..] } else { &fields[3..] };
    dispatch(p, op, Rd { p: fields.as_ptr().cast(), off: 0 }, 2, false) == 1
}

extern "C" fn prim_impl(ctx: *mut ProcessCtx, desc: u64, nargs: u64) -> u64 {
    let p = unsafe { from_ctx(ctx) };
    let desc = descriptor(desc);
    if let Some((op, _)) = desc {
        if op == OP_RECV_NEXT {
            // Advancing a receive cursor cannot allocate, raise, or read any operands.
            p.mbox.advance();
            return 1;
        }
        if op == OP_RECV_TIMEOUT {
            // Resetting receive cursors on timeout cannot allocate, GC, or raise.
            recv_timeout(p);
            return 1;
        }
        if op == OP_NIF_START {
            // Checking whether a NIF is loaded cannot allocate, GC, or raise.
            return if (nargs & !PRIM_BRANCH_ONLY) == 3 {
                b(nif_loaded(p, p.x(0), p.x(1), p.x(2)))
            } else {
                1
            };
        }
    }
    let n = ((nargs & !PRIM_BRANCH_ONLY) as usize).min(abi::CTX_X_MAX_ARGS);
    if desc.is_some_and(|(op, _)| may_create_offheap_binary(op)) {
        gc::collect_wanted_at_call(p, n);
        if p.pending_exit.is_some() {
            return crate::scheduler::exit_helper(p);
        }
    }
    p.live_x = n;
    let r = match desc {
        Some((op, rd)) => dispatch(p, op, rd, n, nargs & PRIM_BRANCH_ONLY != 0),
        None => err(p, Exc::badarg()),
    };
    p.live_x = abi::CTX_X_REG_COUNT;
    r
}
crate::os_thunk!(
    /// `beamrt_prim(ctx, desc, nargs)`: executes primitive descriptor `desc` of
    /// `beamc_prim_table` on `x_regs[0..nargs]` (see the module documentation).
    beamrt_prim => prim_impl; (ctx: *mut ProcessCtx, desc: u64, nargs: u64)
);

#[cfg(test)]
mod tests {
    use super::*;

    /// `may_create_offheap_binary` (the primitives `prim_impl` collects before) and the
    /// compiler's `lower_rt::instr_may_collect` name the same primitives across every `PrimOp`
    /// variant (exhaustive check) and every opcode in `0..1024`.
    #[test]
    fn collecting_prims_match_the_compiler() {
        use beamc_core::ssa::{
            BsKind, CmpOp, FloatOp, InlineBif, IntBitOp, PrimOp, RecordName, RecordRef,
            RecordScope, SsaInstr, TypeTest, ValId,
        };
        let all_prims: [PrimOp; 54] = [
            PrimOp::TypeTest(TypeTest::Integer),
            PrimOp::IsFunctionArity,
            PrimOp::TestArity(1),
            PrimOp::IsTaggedTuple { arity: 2, tag_atom: 1 },
            PrimOp::IsNativeRecord(RecordName { mod_atom: 1, name_atom: 2 }),
            PrimOp::IsRecordAccessible(RecordScope::External),
            PrimOp::Cmp(CmpOp::Eq),
            PrimOp::HasMapFields,
            PrimOp::TupleSetElement { idx: 0 },
            PrimOp::UpdateRecord { size: 2, idxs: vec![0], inplace: false },
            PrimOp::MapGetElements,
            PrimOp::MapPutAssoc,
            PrimOp::MapPutExact,
            PrimOp::PutRecord { record: RecordRef::Any, create: true, keys: vec![1] },
            PrimOp::GetRecordElements { keys: vec![1] },
            PrimOp::GetRecordField { record: RecordRef::Any, field: 1 },
            PrimOp::GetException,
            PrimOp::CatchValue,
            PrimOp::BuildStacktrace,
            PrimOp::RawRaise,
            PrimOp::ReRaise,
            PrimOp::Raise { class: 1 },
            PrimOp::FloatFromTerm,
            PrimOp::FloatUnbox,
            PrimOp::FloatBox,
            PrimOp::FloatArith(FloatOp::Add),
            PrimOp::FloatArith(FloatOp::Sqrt),
            PrimOp::FloatArithUnchecked(FloatOp::Add),
            PrimOp::FloatCmp(CmpOp::Lt),
            PrimOp::FloatTrunc { mod_atom: 1, fun_atom: 2 },
            PrimOp::IntBitOp(IntBitOp::Band),
            PrimOp::Bif { bif: InlineBif::Element, mod_atom: 1, fun_atom: 2 },
            PrimOp::CheckTimeout,
            PrimOp::RecvNext,
            PrimOp::RecvTimeout,
            PrimOp::RecvMarkerReserve,
            PrimOp::RecvMarkerBind,
            PrimOp::RecvMarkerUse,
            PrimOp::RecvMarkerClear,
            PrimOp::BsStartMatch,
            PrimOp::BsGetPosition,
            PrimOp::BsSetPosition,
            PrimOp::BsGetTail,
            PrimOp::BsTestTail { bits: 8 },
            PrimOp::BsTestUnit { unit: 8 },
            PrimOp::BsEnsureAtLeast { bits: 8, unit: 8 },
            PrimOp::BsEnsureExactly { bits: 8 },
            PrimOp::BsMatchString { bits: 8, bytes: vec![0] },
            PrimOp::BsEqual { bits: 8, value: 1 },
            PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 },
            PrimOp::BsSkip { kind: BsKind::Integer, unit: 1, flags: 0 },
            PrimOp::BsInitWritable,
            PrimOp::BsCreateBin { unit: 8, segments: Vec::new() },
            PrimOp::NifStart,
        ];
        // Exhaustiveness guard: adding a `PrimOp` variant fails to compile until added above.
        let mut seen_variants = [false; 53];
        let mut collecting_codes = Vec::new();
        let mut runtime_codes = Vec::new();
        for op in &all_prims {
            let idx = match op {
                PrimOp::TypeTest(_) => 0,
                PrimOp::IsFunctionArity => 1,
                PrimOp::TestArity(_) => 2,
                PrimOp::IsTaggedTuple { .. } => 3,
                PrimOp::IsNativeRecord(_) => 4,
                PrimOp::IsRecordAccessible(_) => 5,
                PrimOp::Cmp(_) => 6,
                PrimOp::HasMapFields => 7,
                PrimOp::TupleSetElement { .. } => 8,
                PrimOp::UpdateRecord { .. } => 9,
                PrimOp::MapGetElements => 10,
                PrimOp::MapPutAssoc => 11,
                PrimOp::MapPutExact => 12,
                PrimOp::PutRecord { .. } => 13,
                PrimOp::GetRecordElements { .. } => 14,
                PrimOp::GetRecordField { .. } => 15,
                PrimOp::GetException => 16,
                PrimOp::CatchValue => 17,
                PrimOp::BuildStacktrace => 18,
                PrimOp::RawRaise => 19,
                PrimOp::ReRaise => 20,
                PrimOp::Raise { .. } => 21,
                PrimOp::FloatFromTerm => 22,
                PrimOp::FloatUnbox => 23,
                PrimOp::FloatBox => 24,
                PrimOp::FloatArith(_) => 25,
                PrimOp::FloatArithUnchecked(_) => 26,
                PrimOp::FloatCmp(_) => 27,
                PrimOp::FloatTrunc { .. } => 28,
                PrimOp::IntBitOp(_) => 29,
                PrimOp::Bif { .. } => 30,
                PrimOp::CheckTimeout => 31,
                PrimOp::RecvNext => 32,
                PrimOp::RecvTimeout => 33,
                PrimOp::RecvMarkerReserve => 34,
                PrimOp::RecvMarkerBind => 35,
                PrimOp::RecvMarkerUse => 36,
                PrimOp::RecvMarkerClear => 37,
                PrimOp::BsStartMatch => 38,
                PrimOp::BsGetPosition => 39,
                PrimOp::BsSetPosition => 40,
                PrimOp::BsGetTail => 41,
                PrimOp::BsTestTail { .. } => 42,
                PrimOp::BsTestUnit { .. } => 43,
                PrimOp::BsEnsureAtLeast { .. } => 44,
                PrimOp::BsEnsureExactly { .. } => 45,
                PrimOp::BsMatchString { .. } => 46,
                PrimOp::BsEqual { .. } => 47,
                PrimOp::BsGet { .. } => 48,
                PrimOp::BsSkip { .. } => 49,
                PrimOp::BsInitWritable => 50,
                PrimOp::BsCreateBin { .. } => 51,
                PrimOp::NifStart => 52,
            };
            seen_variants[idx] = true;
            let ins = SsaInstr::Prim {
                dsts: vec![ValId(0)],
                op: op.clone(),
                args: Vec::new(),
                fail: None,
            };
            let mut out = Vec::new();
            let code = beamc_core::encode::serialize_prim(op, &mut out);
            assert_eq!(code, beamc_core::ssa::prim_opcode(op), "{op:?}");
            let compiler_collects = beamc_core::lower_rt::instr_may_collect(&ins);
            let runtime_collects = may_create_offheap_binary(code);
            assert_eq!(compiler_collects, runtime_collects, "{op:?} (code {code})");
            if compiler_collects {
                collecting_codes.push(code);
            }
            if code != beamc_core::encode::PRIM_OP_CORE_ONLY {
                runtime_codes.push(code);
            }
        }
        assert!(seen_variants.iter().all(|&s| s));
        assert_eq!(runtime_codes.len(), 48);
        assert_eq!(collecting_codes, vec![OP_GET_EXCEPTION, OP_BS_CREATE_BIN]);
        for code in 0..1024u32 {
            assert_eq!(
                may_create_offheap_binary(code),
                collecting_codes.contains(&code),
                "code {code}"
            );
        }
    }

    #[test]
    fn float_box_keeps_only_tagged_terms_visible_to_gc() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        for _ in 0..p.heap_free() / 2 {
            heap::make_cons(&mut p, Eterm::OK, Eterm::NIL);
        }
        assert!(p.heap_free() < 2);

        let bits = 1.25e100_f64.to_bits();
        p.ctx.x_regs[0] = bits;
        p.live_x = 1;
        assert_eq!(float_box(&mut p), 1);
        assert_eq!(p.live_x, 0);
        assert_eq!(p.heap.overflow.used_words(), 2);
        assert_eq!(p.x(0).float_value().to_bits(), bits);

        // Runtime allocation uses an overflow fragment. The next collection
        // sees the boxed result, matching the primitive dispatch's x0 contract.
        p.live_x = 1;
        gc::collect(&mut p, 2, false);
        assert_eq!(p.heap.overflow.used_words(), 0);
        assert_eq!(p.x(0).float_value().to_bits(), bits);
        crate::asm_ctx::free_stack(p.stack.take().unwrap());
    }

    fn update_record(p: &mut Process, size: u32, updates: &[(u32, Eterm)]) -> u64 {
        let mut desc = Vec::new();
        for word in [size, 0, updates.len() as u32] {
            desc.extend_from_slice(&word.to_le_bytes());
        }
        for (index, &(field, value)) in updates.iter().enumerate() {
            desc.extend_from_slice(&field.to_le_bytes());
            p.set_x(1 + index, value);
        }
        dispatch(
            p,
            OP_UPDATE_RECORD,
            Rd {
                p: desc.as_ptr(),
                off: 0,
            },
            1 + updates.len(),
            false,
        )
    }

    #[test]
    fn update_record_preserves_shared_input_and_applies_indices_in_order() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        let original = heap::make_tuple(&mut p, &[Eterm::small(10), Eterm::small(20)]);
        let alias = heap::make_tuple(&mut p, &[original]);
        p.set_x(0, original);
        assert_eq!(
            update_record(
                &mut p,
                2,
                &[
                    (0, Eterm::small(30)),
                    (u32::MAX, Eterm::small(40)),
                    (0, Eterm::small(50)),
                ],
            ),
            1
        );
        let result = p.x(0);
        assert_eq!(result.tuple_elems(), &[Eterm::small(50), Eterm::small(20)]);
        assert_eq!(alias.word_term(0), original);
        assert_eq!(original.tuple_elems(), &[Eterm::small(10), Eterm::small(20)]);
        crate::asm_ctx::free_stack(p.stack.take().unwrap());
    }

    #[test]
    fn update_record_rejects_non_tuple_and_wrong_arity() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        let tuple = heap::make_tuple(&mut p, &[Eterm::small(10)]);
        for input in [Eterm::small(10), tuple] {
            p.set_x(0, input);
            assert_eq!(update_record(&mut p, 2, &[(0, Eterm::small(20))]), 0);
            assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
            assert_eq!(Eterm(p.ctx.exc_reason), crate::atom!("badarg"));
        }
        crate::asm_ctx::free_stack(p.stack.take().unwrap());
    }

    #[test]
    fn update_record_copies_large_tuple_across_fragments() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        let child = heap::make_tuple(&mut p, &[Eterm::small(10)]);
        let replacement = heap::make_tuple(&mut p, &[Eterm::small(20)]);
        let original = heap::make_tuple(&mut p, &[child; 4096]);
        p.set_x(0, original);
        assert_eq!(update_record(&mut p, 4096, &[(4095, replacement)]), 1);
        let result = p.x(0);
        assert!(p.heap.overflow.contains(original.ptr_addr()));
        assert!(p.heap.overflow.ranges().any(|(start, end)| {
            let range = start..end;
            range.contains(&result.ptr_addr()) && !range.contains(&original.ptr_addr())
        }));

        p.set_x(1, original);
        p.live_x = 2;
        crate::gc::collect(&mut p, 0, true);
        let result = p.x(0);
        let original = p.x(1);
        assert_eq!(result.arity(), 4096);
        assert_eq!(result.word_term(0), original.word_term(0));
        assert_eq!(original.word_term(4095).word_term(0), Eterm::small(10));
        assert_eq!(result.word_term(4095).word_term(0), Eterm::small(20));
        crate::asm_ctx::free_stack(p.stack.take().unwrap());
    }

    fn make_append_byte_desc(u0: u32) -> Vec<u8> {
        let mut d = Vec::new();
        let push = |v: &mut Vec<u8>, x: u32| v.extend_from_slice(&x.to_le_bytes());
        push(&mut d, 8); // overall unit
        push(&mut d, 2); // 2 segments
                         // seg 0: BSK_APPEND, unit = u0, flags = 0, empty bytes
        push(&mut d, BSK_APPEND);
        push(&mut d, u0);
        push(&mut d, 0);
        push(&mut d, 0);
        // seg 1: BSK_INTEGER, unit = 1, flags = 0, empty bytes
        push(&mut d, BSK_INTEGER);
        push(&mut d, 1);
        push(&mut d, 0);
        push(&mut d, 0);
        d
    }

    #[test]
    fn bs_append_checks_acc_unit() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(
            1,
            crate::process::Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        let mut bytes = Vec::with_capacity(128);
        bytes.resize(65, b'a');
        let acc_odd = heap::make_binary_from_vec(&mut p, bytes);
        p.set_x(0, acc_odd);
        p.set_x(1, crate::atom!("all"));
        p.set_x(2, Eterm::small(b'x' as i64));
        p.set_x(3, Eterm::small(8));

        let d16 = make_append_byte_desc(16);
        let rd16 = Rd {
            p: d16.as_ptr(),
            off: 0,
        };
        assert!(bs_create(&mut p, rd16, 4).is_err());

        // The failed operation leaves the odd accumulator's reserved suffix available.
        let d8 = make_append_byte_desc(8);
        let rd8 = Rd {
            p: d8.as_ptr(),
            off: 0,
        };
        let out = bs_create(&mut p, rd8, 4).expect("byte-aligned accumulator");
        assert_eq!(out.word(1), acc_odd.word(1));
        assert_eq!(binary::byte_size(out), 66);

        // A refc binary whose length meets a wider unit also appends in place.
        p.set_x(0, out);
        let next = bs_create(&mut p, rd16, 4).expect("66 bytes meet unit 16");
        assert_eq!(next.word(1), out.word(1));
        assert_eq!(binary::as_bytes(next).map(|b| &b[65..]), Some(&b"xx"[..]));

        if let Some(s) = p.stack.take() {
            crate::asm_ctx::free_stack(s);
        }
    }

    /// Track 12B: an integer / float segment or a skip whose size operand is the atom `all`
    /// (only possible as a runtime value: no OTP 29 compiler emits it) does not match, as in
    /// ERTS; so does a binary segment / skip whose run-time size is `all`. Only the literal
    /// default size takes the rest.
    #[test]
    fn seg_size_all_fails_integer_float_and_skip() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(1, crate::process::Entry::Compiled(0), crate::process::MIN_HEAP_SIZE, stack);
        let all = crate::atom!("all");
        let b = heap::make_binary(&mut p, &[1, 2, 3, 4, 5, 6, 7, 8]);
        let mc = start_match(&mut p, b).unwrap();
        assert!(bs_get(&mut p, BSK_INTEGER, 1, 0, &[mc, all]).is_none());
        assert!(bs_get(&mut p, BSK_FLOAT, 1, 0, &[mc, all]).is_none());
        assert!(!bs_skip(&mut p, BSK_INTEGER, 1, 0, &[mc, all]));
        // Nothing moved: an 8-bit integer is still the first byte.
        assert_eq!(bs_get(&mut p, BSK_INTEGER, 1, 0, &[mc, Eterm::small(8)]), Some(Eterm::small(1)));
        assert!(bs_skip(&mut p, BSK_INTEGER, 8, 0, &[mc, Eterm::small(2)]));
        assert_eq!(bs_get(&mut p, BSK_INTEGER, 8, 0, &[mc, Eterm::small(1)]), Some(Eterm::small(4)));
        // Binary: a run-time `all` is an invalid size; the literal default size (the
        // compiler's `BS_FLAG_DEFAULT_SIZE` mark) is the rest.
        let default = beamc_core::ssa::BS_FLAG_DEFAULT_SIZE;
        assert!(bs_get(&mut p, BSK_BINARY, 8, 0, &[mc, all]).is_none());
        assert!(!bs_skip(&mut p, BSK_BINARY, 8, 0, &[mc, all]));
        let rest = bs_get(&mut p, BSK_BINARY, 8, default, &[mc, all]).unwrap();
        assert_eq!(binary::byte_size(rest), 4);
        let mc2 = start_match(&mut p, b).unwrap();
        assert!(bs_skip(&mut p, BSK_BINARY, 8, default, &[mc2, all]));
        assert_eq!(mc_pos(mc2).1, 0);
        if let Some(s) = p.stack.take() {
            crate::asm_ctx::free_stack(s);
        }
    }

    #[test]
    fn re_raise_raw_preserves_lazy_pcs_and_materializes_on_demand() {
        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let mut p = Process::new(
            1,
            crate::process::Entry::Compiled(0),
            crate::process::MIN_HEAP_SIZE,
            stack,
        );
        let pcs = vec![0x1111_2222usize, 0x3333_4444usize];
        p.raw_trace = pcs.clone();
        p.ctx.exc_trace = Eterm::NIL.0;

        let raw = raw_stacktrace(&mut p, abi::EXC_EXIT);
        p.raw_trace.clear();

        // `OP_RE_RAISE` path: restores raw PCs lazily without materializing `exc_trace`.
        let reason = crate::atom!("stopped");
        assert_eq!(re_raise_raw(&mut p, None, raw, reason), 0);
        assert_eq!(p.ctx.exc_class, abi::EXC_EXIT);
        assert_eq!(p.ctx.exc_reason, reason.0);
        assert_eq!(Eterm(p.ctx.exc_trace), Eterm::NIL);
        assert_eq!(p.raw_trace, pcs);

        // `OP_RAW_RAISE` path with explicit class override: still lazy.
        p.raw_trace.clear();
        assert_eq!(re_raise_raw(&mut p, Some(abi::EXC_ERROR), raw, reason), 0);
        assert_eq!(p.ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(Eterm(p.ctx.exc_trace), Eterm::NIL);
        assert_eq!(p.raw_trace, pcs);

        // Explicit symbolic stacktrace list (e.g. `erlang:raise/3` with user list) is preserved.
        let sym = heap::make_list(&mut p, &[crate::atom!("frame")]);
        assert_eq!(re_raise_raw(&mut p, Some(abi::EXC_THROW), sym, reason), 0);
        assert_eq!(p.ctx.exc_class, abi::EXC_THROW);
        assert_eq!(Eterm(p.ctx.exc_trace), sym);
        assert!(p.raw_trace.is_empty());

        if let Some(s) = p.stack.take() {
            crate::asm_ctx::free_stack(s);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn op_recv_marker_reserve_exits_immediately_after_fetch() {
        use crate::process::{PendingExit, Y_EXIT};

        #[unsafe(naked)]
        unsafe extern "C" fn trampoline() {
            #[cfg(target_arch = "x86_64")]
            core::arch::naked_asm!(
                "mov rdi, r15",
                "call {run}",
                "ud2",
                run = sym run_entry,
            );
            #[cfg(target_arch = "aarch64")]
            core::arch::naked_asm!(
                "mov x0, x28",
                "bl {run}",
                "brk #0",
                run = sym run_entry,
            );
        }
        extern "C" fn run_entry(ctx: *mut crate::process::ProcessCtx) {
            let p = unsafe { crate::process::from_ctx(ctx) };
            let _ = dispatch(p, OP_RECV_MARKER_RESERVE, Rd { p: core::ptr::null(), off: 0 }, 0, false);
            panic!("OP_RECV_MARKER_RESERVE returned to compiled code with pending_exit set");
        }

        let g = crate::scheduler::TestProcGuard::register(990_403);
        let p = unsafe { g.cell.proc_mut() };
        p.mbox.push(crate::heap::OwnedTerm::immediate(Eterm::small(88)), false);
        p.pending_exit = PendingExit::Some(crate::heap::OwnedTerm::immediate(Eterm::KILLED));

        let stack = crate::asm_ctx::alloc_stack(64 * 1024);
        let ctx_ptr = p.ctx_ptr();
        p.switch_sp = unsafe {
            crate::asm_ctx::init_stack(&stack, ctx_ptr, trampoline as *const () as usize)
        };
        unsafe { crate::asm_ctx::beamrt_ctx_switch_in(ctx_ptr) };

        assert_eq!(p.yield_reason, Y_EXIT);
        assert!(p.pending_exit.is_none());
        assert_eq!(p.exit_reason.as_ref().map(|r| r.term), Some(Eterm::KILLED));
        crate::asm_ctx::free_stack(stack);
    }

}
