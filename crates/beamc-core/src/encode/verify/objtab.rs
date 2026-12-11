//! `verify_object_tables` (V1.7d): decode the stack-map table as the driver finally wrote it
//! into the object (after `obj_stackmap` repacked it: shared root prefixes, packed or compact
//! rows, optionally zlib-compressed stream chunks) and check that it is exactly the table
//! `verify_encoded` validated (`CompiledProgram::stack_maps`).
//!
//! The decoder follows the layouts of `abi_names::tables` (the single source the runtime's
//! `beamrt::stackmap` reads too) but is fail-closed where the runtime is lenient: unknown root
//! kinds, rows past the page, unconsumed stream bytes or descriptors out of range are errors.
//! Every loop is bounded by the input length or a header count checked against it; compressed
//! chunks are inflated with the declared raw length as the output bound (`inflate`).

use alloc::vec::Vec;

use crate::abi::{GcLocKind, GcRootKind, StackMapEntry};
use crate::abi_names::tables::{
    COMPACT_STACK_MAPS, COMPACT_STACK_MAP_BLOCK_ROWS, COMPACT_STACK_MAP_DEFLATED, COMPACT_STACK_MAP_V2_SCALED,
    PACKED_STACK_MAPS, PACKED_STACK_MAP_BLOCK_ROWS, PACKED_STACK_MAP_WORD_PCS, REFLECTION_RAW_BLOCK,
    SCALED_STACK_MAP_BINARY_BASE, SCALED_V2_BINARY_BASE, SCALED_V2_CSR_MASK_BASE, SCALED_V2_REG_BINARY_BASE,
    SCALED_V2_REG_TERM_BASE, STACK_MAP_DESCRIPTOR_BITS, STACK_MAP_DESCRIPTOR_MASK, STACK_MAP_PAGE_SHIFT,
    STACK_MAP_PC_MASK, STACK_MAP_SLOT_SCALE, STACK_MAP_WIDE_ROOT,
};

/// A decoded root: `(loc kind, root kind, reg or slot)`.
pub type Root = (u8, u8, i16);
/// A logical stream and the byte span of every block in it.
type Stream = (Vec<u8>, Vec<(usize, usize)>);

/// One decoded row: `(pc, frame size, roots as (loc kind, root kind, reg or slot))`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Row {
    pub pc: u32,
    pub frame_size: u16,
    pub roots: Vec<(u8, u8, i16)>,
}

fn rd8(b: &[u8], at: usize) -> Option<u8> {
    if at < b.len() {
        Some(b[at])
    } else {
        None
    }
}

fn rd16(b: &[u8], at: usize) -> Option<u16> {
    if at < b.len() && at + 2 <= b.len() {
        Some(u16::from(b[at]) | (u16::from(b[at + 1]) << 8))
    } else {
        None
    }
}

fn rd32(b: &[u8], at: usize) -> Option<u32> {
    if at < b.len() && at + 4 <= b.len() {
        Some(u32::from(b[at]) | (u32::from(b[at + 1]) << 8) | (u32::from(b[at + 2]) << 16) | (u32::from(b[at + 3]) << 24))
    } else {
        None
    }
}

/// Unsigned LEB128 (at most 5 bytes, value fits `u32`) at `*at`, advancing it; `end` bounds it.
fn uleb(b: &[u8], at: &mut usize, end: usize) -> Option<u32> {
    let mut value: u32 = 0;
    let mut shift: u32 = 0;
    let mut done = false;
    let mut ok = true;
    while ok && !done {
        if *at >= end || *at >= b.len() || shift > 28 {
            ok = false;
        } else {
            let byte = b[*at];
            *at += 1;
            if shift == 28 && byte > 15 {
                ok = false;
            } else {
                value = value | (u32::from(byte & 127) << shift);
                if byte < 128 {
                    done = true;
                }
                shift += 7;
            }
        }
    }
    if ok {
        Some(value)
    } else {
        None
    }
}

/// A wide root record (`StackMapTableRoot`): kinds must be known values.
fn wide_root(b: &[u8], at: usize) -> Option<(u8, u8, i16)> {
    let loc = rd8(b, at)?;
    let kind = rd8(b, at + 1)?;
    let slot = rd16(b, at + 2)? as i16;
    let loc_ok = if loc == GcLocKind::PhysReg as u8 || loc == GcLocKind::StackSlot as u8 || loc == GcLocKind::SavedCsrMask as u8 { true } else { false };
    let kind_ok = if kind == GcRootKind::TaggedTerm as u8 || kind == GcRootKind::RawHeapPtr as u8 || kind == GcRootKind::BinaryMatchBase as u8 { true } else { false };
    if loc_ok && kind_ok {
        Some((loc, kind, slot))
    } else {
        None
    }
}

/// A one-byte scaled root (`StaticRoots::Scaled` / `ScaledV2` of the runtime).
fn scaled_root(raw: u8, v2: bool) -> (u8, u8, i16) {
    let slot = GcLocKind::StackSlot as u8;
    let term = GcRootKind::TaggedTerm as u8;
    let bin = GcRootKind::BinaryMatchBase as u8;
    let scale = STACK_MAP_SLOT_SCALE as i16;
    if !v2 {
        if raw < SCALED_STACK_MAP_BINARY_BASE {
            (slot, term, i16::from(raw) * scale)
        } else {
            (slot, bin, i16::from(raw - SCALED_STACK_MAP_BINARY_BASE) * scale)
        }
    } else if raw >= SCALED_V2_CSR_MASK_BASE {
        (GcLocKind::SavedCsrMask as u8, term, i16::from(raw - SCALED_V2_CSR_MASK_BASE) + 1)
    } else if raw >= SCALED_V2_REG_BINARY_BASE {
        (GcLocKind::PhysReg as u8, bin, i16::from(raw - SCALED_V2_REG_BINARY_BASE))
    } else if raw >= SCALED_V2_REG_TERM_BASE {
        (GcLocKind::PhysReg as u8, term, i16::from(raw - SCALED_V2_REG_TERM_BASE))
    } else if raw >= SCALED_V2_BINARY_BASE {
        (slot, bin, i16::from(raw - SCALED_V2_BINARY_BASE) * scale)
    } else {
        (slot, term, i16::from(raw) * scale)
    }
}

/// `count` wide roots starting at record `first` of the root array at byte `base` (`n` records).
fn wide_roots(b: &[u8], base: usize, n: usize, first: usize, count: usize) -> Option<Vec<(u8, u8, i16)>> {
    if first > n || count > n - first {
        return None;
    }
    let mut v = Vec::with_capacity(count);
    let mut ok = true;
    let mut k = 0;
    while k < count && ok {
        match wide_root(b, base + (first + k) * 4) {
            Some(r) => v.push(r),
            None => ok = false,
        }
        k += 1;
    }
    if ok {
        Some(v)
    } else {
        None
    }
}

/// Decoded layout of a packed / compact table.
struct Packed {
    pages: usize,
    page_count: usize,
    blocks: usize,
    block_count: usize,
    stream: Vec<u8>,
    /// Per block: `(start, end)` of its bytes in `stream` (chunk-clipped for deflated tables).
    spans: Vec<(usize, usize)>,
    pc_scale: u32,
    max_rows: usize,
}

/// Decode every row of a stack-map table written as `table` (`TableHeader` first). `packed` /
/// `compact` are what the program descriptor says about it.
pub fn decode_stack_maps(table: &[u8], packed: bool, compact: bool) -> Option<Vec<Row>> {
    let count = rd32(table, 0)? as usize;
    let extra = rd32(table, 4)?;
    if packed || compact {
        decode_packed(table, count, extra, compact)
    } else if extra & COMPACT_STACK_MAPS == 0 {
        decode_flat(table, count, extra as usize)
    } else {
        decode_paged(table, count, (extra & !COMPACT_STACK_MAPS) as usize)
    }
}

fn decode_flat(t: &[u8], count: usize, root_count: usize) -> Option<Vec<Row>> {
    let roots = 8 + count.checked_mul(16)?;
    if roots.checked_add(root_count.checked_mul(4)?)? > t.len() {
        return None;
    }
    let mut rows = Vec::with_capacity(count);
    let mut ok = true;
    let mut i = 0;
    while i < count && ok {
        let at = 8 + i * 16;
        match (rd32(t, at), rd16(t, at + 4), rd16(t, at + 6), rd32(t, at + 8)) {
            (Some(pc), Some(frame), Some(n), Some(first)) => match wide_roots(t, roots, root_count, first as usize, n as usize) {
                Some(r) => rows.push(Row { pc, frame_size: frame, roots: r }),
                None => ok = false,
            },
            _ => ok = false,
        }
        i += 1;
    }
    if ok {
        Some(rows)
    } else {
        None
    }
}

fn decode_paged(t: &[u8], count: usize, root_count: usize) -> Option<Vec<Row>> {
    let page_count = rd32(t, 8)? as usize;
    let desc_count = rd32(t, 12)? as usize;
    let pages = 16;
    let rows_at = pages + (page_count.checked_add(1)?).checked_mul(4)?;
    let descs = rows_at + count.checked_mul(4)?;
    let roots = descs + desc_count.checked_mul(8)?;
    if roots.checked_add(root_count.checked_mul(4)?)? > t.len() {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut ok = rd32(t, pages)? == 0 && rd32(t, pages + page_count * 4)? as usize == count;
    let mut p = 0;
    while p < page_count && ok {
        let (lo, hi) = (rd32(t, pages + p * 4)? as usize, rd32(t, pages + p * 4 + 4)? as usize);
        ok = lo <= hi && hi <= count && page_rows(t, rows_at, descs, desc_count, roots, root_count, p, lo, hi, &mut out);
        p += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn page_rows(
    t: &[u8],
    rows_at: usize,
    descs: usize,
    desc_count: usize,
    roots: usize,
    root_count: usize,
    page: usize,
    lo: usize,
    hi: usize,
    out: &mut Vec<Row>,
) -> bool {
    let mut ok = true;
    let mut r = lo;
    while r < hi && ok {
        match rd32(t, rows_at + r * 4) {
            None => ok = false,
            Some(word) => {
                let id = (word & STACK_MAP_DESCRIPTOR_MASK) as usize;
                let low = word >> STACK_MAP_DESCRIPTOR_BITS;
                if id >= desc_count {
                    ok = false;
                } else {
                    let d = descs + id * 8;
                    match (rd32(t, d), rd16(t, d + 4), rd16(t, d + 6)) {
                        (Some(first), Some(frame), Some(n)) => match wide_roots(t, roots, root_count, first as usize, n as usize) {
                            Some(rs) => out.push(Row { pc: ((page as u32) << STACK_MAP_PAGE_SHIFT) | low, frame_size: frame, roots: rs }),
                            None => ok = false,
                        },
                        _ => ok = false,
                    }
                }
            }
        }
        r += 1;
    }
    ok
}

fn decode_packed(t: &[u8], count: usize, extra: u32, compact: bool) -> Option<Vec<Row>> {
    if extra & (COMPACT_STACK_MAPS | PACKED_STACK_MAPS) != PACKED_STACK_MAPS {
        return None;
    }
    let page_count = rd32(t, 8)? as usize;
    let block_word = rd32(t, 12)?;
    let stream_bytes = rd32(t, 16)? as usize;
    let desc_count = rd32(t, 20)? as usize;
    let block_count = (block_word & !PACKED_STACK_MAP_WORD_PCS) as usize;
    let wide_count = (extra & !PACKED_STACK_MAPS) as usize;
    if block_count == 0 || block_count > count {
        return None;
    }
    let header_end = if compact { 40 } else { 24 };
    let pages = header_end;
    let blocks = pages + (page_count.checked_add(1)?).checked_mul(4)?;
    let stream_at = blocks + block_count.checked_mul(8)?;
    let descs = stream_at.checked_add(stream_bytes)?.next_multiple_of(4);
    if descs > t.len() {
        return None;
    }
    let pc_scale = if block_word & PACKED_STACK_MAP_WORD_PCS == 0 { 1 } else { 4 };
    let max_rows = if compact { COMPACT_STACK_MAP_BLOCK_ROWS } else { PACKED_STACK_MAP_BLOCK_ROWS };
    let raw_stream = &t[stream_at..stream_at + stream_bytes];
    let deflated = compact && rd32(t, 24 + 12)? & COMPACT_STACK_MAP_DEFLATED != 0;
    let (stream, spans) = if deflated {
        inflate_stream(t, blocks, block_count, raw_stream)?
    } else {
        (raw_stream.to_vec(), plain_spans(t, blocks, block_count, stream_bytes)?)
    };
    let p = Packed { pages, page_count, blocks, block_count, stream, spans, pc_scale, max_rows };
    let positions = row_positions(t, &p)?;
    if positions.len() != count {
        return None;
    }
    if compact {
        compact_frames(t, descs, desc_count, wide_count, &positions)
    } else {
        packed_frames(t, descs, desc_count, wide_count, &positions)
    }
}

/// Block byte spans of a plain stream: `[offset, next offset)`, the last up to the stream end.
fn plain_spans(t: &[u8], blocks: usize, n: usize, len: usize) -> Option<Vec<(usize, usize)>> {
    let mut v = Vec::with_capacity(n);
    let mut ok = true;
    let mut i = 0;
    while i < n && ok {
        let start = rd32(t, blocks + i * 8);
        let end = if i + 1 < n { rd32(t, blocks + (i + 1) * 8) } else { Some(len as u32) };
        match (start, end) {
            (Some(s), Some(e)) => {
                if s <= e && e as usize <= len {
                    v.push((s as usize, e as usize));
                } else {
                    ok = false;
                }
            }
            _ => ok = false,
        }
        i += 1;
    }
    if ok {
        Some(v)
    } else {
        None
    }
}

/// A deflated compact stream: `[chunk count][starts][ReflectionBlock records][payload]`.
/// Inflates every chunk (declared raw length as the bound, exact length required), lays them
/// out at their declared starts, and clips each block to its chunk as the runtime does.
fn inflate_stream(t: &[u8], blocks: usize, n: usize, s: &[u8]) -> Option<Stream> {
    let chunks = rd32(s, 0)? as usize;
    let starts = 4;
    let recs = starts + chunks.checked_mul(4)?;
    let payload = recs + chunks.checked_mul(12)?;
    if payload > s.len() || chunks == 0 {
        return None;
    }
    let mut stream: Vec<u8> = Vec::new();
    let mut bounds: Vec<(usize, usize)> = Vec::with_capacity(chunks);
    let mut ok = true;
    let mut c = 0;
    while c < chunks && ok {
        match inflate_chunk(s, starts, recs, payload, c) {
            Some((start, bytes)) => {
                ok = start == stream.len();
                bounds.push((start, start + bytes.len()));
                stream.extend_from_slice(&bytes);
            }
            None => ok = false,
        }
        c += 1;
    }
    if !ok {
        return None;
    }
    let mut spans = Vec::with_capacity(n);
    let mut i = 0;
    while i < n && ok {
        match block_span(t, blocks, n, i, &bounds) {
            Some(sp) => spans.push(sp),
            None => ok = false,
        }
        i += 1;
    }
    if ok {
        Some((stream, spans))
    } else {
        None
    }
}

/// Chunk `c`: its declared start and its raw bytes.
fn inflate_chunk(s: &[u8], starts: usize, recs: usize, payload: usize, c: usize) -> Option<(usize, Vec<u8>)> {
    let start = rd32(s, starts + c * 4)? as usize;
    let raw_len = rd32(s, recs + c * 12)? as usize;
    let off = rd32(s, recs + c * 12 + 4)? as usize;
    let len_word = rd32(s, recs + c * 12 + 8)?;
    let len = (len_word & !REFLECTION_RAW_BLOCK) as usize;
    let from = payload.checked_add(off)?;
    if from.checked_add(len)? > s.len() {
        return None;
    }
    let src = &s[from..from + len];
    let bytes = if len_word & REFLECTION_RAW_BLOCK != 0 {
        if len != raw_len {
            return None;
        }
        src.to_vec()
    } else {
        let out = super::inflate::inflate_zlib(src, raw_len)?;
        if out.len() != raw_len {
            return None;
        }
        out
    };
    Some((start, bytes))
}

/// Block `i`'s bytes: from its offset to the next block's offset, clipped to its chunk.
fn block_span(t: &[u8], blocks: usize, n: usize, i: usize, bounds: &[(usize, usize)]) -> Option<(usize, usize)> {
    let offset = rd32(t, blocks + i * 8)? as usize;
    let mut c = 0;
    let mut found = bounds.len();
    while c < bounds.len() {
        if bounds[c].0 <= offset {
            found = c;
        }
        c += 1;
    }
    if found == bounds.len() || offset > bounds[found].1 {
        return None;
    }
    let chunk_end = bounds[found].1;
    let end = if i + 1 < n {
        let next = rd32(t, blocks + (i + 1) * 8)? as usize;
        if next < offset {
            return None;
        }
        if next < chunk_end {
            next
        } else {
            chunk_end
        }
    } else {
        chunk_end
    };
    Some((offset, end))
}

/// Every row of a packed / compact table in table order: `(pc, descriptor index)`. Blocks of
/// each page are consecutive and ordered; a block's tokens must consume exactly its bytes.
fn row_positions(t: &[u8], p: &Packed) -> Option<Vec<(u32, usize)>> {
    if rd32(t, p.pages)? != 0 || rd32(t, p.pages + p.page_count * 4)? as usize != p.block_count {
        return None;
    }
    let mut out = Vec::new();
    let mut ok = true;
    let mut page = 0;
    while page < p.page_count && ok {
        match (rd32(t, p.pages + page * 4), rd32(t, p.pages + page * 4 + 4)) {
            (Some(lo), Some(hi)) => {
                ok = lo <= hi && hi as usize <= p.block_count && page_blocks(t, p, page, lo as usize, hi as usize, &mut out);
            }
            _ => ok = false,
        }
        page += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

fn page_blocks(t: &[u8], p: &Packed, page: usize, lo: usize, hi: usize, out: &mut Vec<(u32, usize)>) -> bool {
    let mut ok = true;
    let mut prev_end: u32 = 0;
    let mut b = lo;
    while b < hi && ok {
        match (rd16(t, p.blocks + b * 8 + 4), rd16(t, p.blocks + b * 8 + 6)) {
            (Some(first_pc), Some(rows)) => {
                let first = u32::from(first_pc);
                // Blocks of a page are ordered by their first row (the runtime's lookup
                // partitions on it) and a row belongs to the last block starting at or before it.
                ok = if (b == lo || first >= prev_end) && usize::from(rows) <= p.max_rows && rows > 0 { true } else { false };
                if ok {
                    match block_rows(p, b, page, first, usize::from(rows), out) {
                        Some(last) => prev_end = last + 1,
                        None => ok = false,
                    }
                }
            }
            _ => ok = false,
        }
        b += 1;
    }
    ok
}

/// `position + (token >> 1) * scale`, `None` on overflow.
fn advance(position: u32, token: u32, scale: u32) -> Option<u32> {
    match (token >> 1).checked_mul(scale) {
        Some(step) => position.checked_add(step),
        None => None,
    }
}

/// Decode one block's rows; returns the last row's in-page position.
fn block_rows(p: &Packed, b: usize, page: usize, first: u32, rows: usize, out: &mut Vec<(u32, usize)>) -> Option<u32> {
    let (mut at, end) = p.spans[b];
    let mut position = first;
    let mut descriptor: Option<usize> = None;
    let mut ok = true;
    let mut r = 0;
    while r < rows && ok {
        match uleb(&p.stream, &mut at, end) {
            None => ok = false,
            Some(token) => {
                match advance(position, token, p.pc_scale) {
                    None => ok = false,
                    Some(next) => {
                        ok = if next <= STACK_MAP_PC_MASK && (r == 0 || next > position) { true } else { false };
                        position = next;
                        if ok && token & 1 != 0 {
                            match uleb(&p.stream, &mut at, end) {
                                Some(d) => descriptor = Some(d as usize),
                                None => ok = false,
                            }
                        }
                        match descriptor {
                            Some(d) => {
                                if ok {
                                    out.push((((page as u32) << STACK_MAP_PAGE_SHIFT) | position, d));
                                }
                            }
                            None => ok = false,
                        }
                    }
                }
            }
        }
        r += 1;
    }
    if ok && at == end {
        Some(position)
    } else {
        None
    }
}

fn packed_frames(t: &[u8], descs: usize, desc_count: usize, wide_count: usize, rows: &[(u32, usize)]) -> Option<Vec<Row>> {
    let roots = descs + desc_count.checked_mul(8)?;
    if roots.checked_add(wide_count.checked_mul(4)?)? > t.len() {
        return None;
    }
    let mut out = Vec::with_capacity(rows.len());
    let mut ok = true;
    let mut i = 0;
    while i < rows.len() && ok {
        let (pc, id) = rows[i];
        if id >= desc_count {
            ok = false;
        } else {
            let d = descs + id * 8;
            match (rd32(t, d), rd16(t, d + 4), rd16(t, d + 6)) {
                (Some(first), Some(frame), Some(n)) => match wide_roots(t, roots, wide_count, first as usize, n as usize) {
                    Some(rs) => out.push(Row { pc, frame_size: frame, roots: rs }),
                    None => ok = false,
                },
                _ => ok = false,
            }
        }
        i += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

/// Compact frames: 4-byte descriptors (or escapes to full overflow descriptors), wide roots and
/// one-byte scaled roots (`CompactStackMapHeader` at byte 24).
fn compact_frames(t: &[u8], descs: usize, desc_count: usize, wide_count: usize, rows: &[(u32, usize)]) -> Option<Vec<Row>> {
    let overflow_count = rd32(t, 24)? as usize;
    let scaled_count = rd32(t, 28)? as usize;
    let frame_scale = rd32(t, 32)?;
    let flags = rd32(t, 36)?;
    if !(frame_scale == 8 || frame_scale == 16)
        || flags & !(COMPACT_STACK_MAP_DEFLATED | COMPACT_STACK_MAP_V2_SCALED) != 0
        || overflow_count > desc_count
    {
        return None;
    }
    let v2 = if flags & COMPACT_STACK_MAP_V2_SCALED != 0 { true } else { false };
    let overflow = descs + desc_count.checked_mul(4)?;
    let wide = overflow + overflow_count.checked_mul(8)?;
    let scaled = wide + wide_count.checked_mul(4)?;
    if scaled.checked_add(scaled_count)? > t.len() {
        return None;
    }
    let lay = Compact { descs, desc_count, overflow, overflow_count, wide, wide_count, scaled, scaled_count, frame_scale: frame_scale as u16, v2 };
    let mut out = Vec::with_capacity(rows.len());
    let mut ok = true;
    let mut i = 0;
    while i < rows.len() && ok {
        match compact_frame(t, &lay, rows[i].1) {
            Some((frame, roots)) => out.push(Row { pc: rows[i].0, frame_size: frame, roots }),
            None => ok = false,
        }
        i += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

struct Compact {
    descs: usize,
    desc_count: usize,
    overflow: usize,
    overflow_count: usize,
    wide: usize,
    wide_count: usize,
    scaled: usize,
    scaled_count: usize,
    frame_scale: u16,
    v2: bool,
}

fn compact_frame(t: &[u8], c: &Compact, id: usize) -> Option<(u16, Vec<Root>)> {
    if id >= c.desc_count {
        return None;
    }
    let packed = crate::abi_names::tables::CompactStackMapDescriptor { bits: rd32(t, c.descs + id * 4)? };
    let (first_root, frame, count) = match packed.overflow_index() {
        Some(o) => {
            if o >= c.overflow_count {
                return None;
            }
            let d = c.overflow + o * 8;
            (rd32(t, d)?, rd16(t, d + 4)?, rd16(t, d + 6)?)
        }
        None => {
            let d = packed.decode(c.frame_scale);
            (d.first_root, d.frame_size, d.root_count)
        }
    };
    let start = (first_root & !STACK_MAP_WIDE_ROOT) as usize;
    let n = usize::from(count);
    if first_root & STACK_MAP_WIDE_ROOT != 0 {
        let roots = wide_roots(t, c.wide, c.wide_count, start, n)?;
        Some((frame, roots))
    } else {
        if start > c.scaled_count || n > c.scaled_count - start {
            return None;
        }
        let mut roots = Vec::with_capacity(n);
        let mut k = 0;
        while k < n {
            roots.push(scaled_root(t[c.scaled + start + k], c.v2));
            k += 1;
        }
        Some((frame, roots))
    }
}

/// The decoded table must be exactly `want` (same rows in pc order, same frame sizes, same
/// roots in the same order).
pub fn same_stack_maps(rows: &[Row], want: &[StackMapEntry]) -> bool {
    let mut ok = if rows.len() == want.len() { true } else { false };
    let mut i = 0;
    while i < rows.len() && ok {
        let w = &want[i];
        ok = rows[i].pc == w.pc_offset && rows[i].frame_size == w.frame_size && rows[i].roots.len() == w.roots.len();
        let mut k = 0;
        while k < w.roots.len() && ok {
            let r = &w.roots[k];
            ok = rows[i].roots[k] == (r.loc_kind as u8, r.root_kind as u8, r.reg_or_slot);
            k += 1;
        }
        i += 1;
    }
    ok
}

fn verr(msg: &str) -> crate::CompileError {
    crate::CompileError::new("verify", alloc::string::String::from(msg))
}

/// The descriptor version a program without a descriptor is linked under: the one its startup
/// glue will write (`encode::program_desc_magic`), from the validated table headers.
fn implied_magic(out: &crate::encode::CompiledProgram) -> u64 {
    use crate::abi_names::tables::{COMPACT_PCLN, COMPACT_STACK_MAPS, PAGED_PCLN, PROGRAM_DESC_MAGIC_PAGED_PCLN};
    let pcln = table_extra(out, crate::abi::SYM_PCLN_TABLE);
    let sm = table_extra(out, crate::abi::SYM_STACKMAP_TABLE);
    if pcln & (COMPACT_PCLN | PAGED_PCLN) == COMPACT_PCLN | PAGED_PCLN {
        PROGRAM_DESC_MAGIC_PAGED_PCLN
    } else if sm & COMPACT_STACK_MAPS == COMPACT_STACK_MAPS {
        crate::abi_names::PROGRAM_DESC_MAGIC_PAGED_STACK_MAPS
    } else {
        crate::abi_names::PROGRAM_DESC_MAGIC
    }
}

/// The header `extra` word of the validated `.rodata` table at `symbol` (0 if absent).
fn table_extra(out: &crate::encode::CompiledProgram, symbol: &str) -> u32 {
    match super::lits::find(out, symbol) {
        Some(i) => {
            let rodata = match out.symbols[i].section {
                crate::encode::SymSection::Rodata => true,
                _ => false,
            };
            if rodata {
                match rd32(&out.rodata, out.symbols[i].offset as usize + 4) {
                    Some(e) => e,
                    None => 0,
                }
            } else {
                0
            }
        }
        None => 0,
    }
}

/// The descriptor magic word (feature flags included) of the validated program `out`: the word
/// at its `PROGRAM_DESC_SYMBOL` in `.relro`; the unversioned magic when it has no descriptor
/// (no startup glue), with whether it has one. `None` if the descriptor symbol is there but does not hold a word.
fn validated_magic(out: &crate::encode::CompiledProgram) -> Option<(bool, u64)> {
    match super::lits::find(out, crate::abi_names::PROGRAM_DESC_SYMBOL) {
        None => Some((false, implied_magic(out))),
        Some(i) => {
            let s = &out.symbols[i];
            let at = s.offset as usize;
            let relro = match s.section {
                crate::encode::SymSection::Relro => true,
                _ => false,
            };
            match (relro, rd32(&out.relro, at), rd32(&out.relro, at + 4)) {
                (true, Some(lo), Some(hi)) => Some((true, u64::from(lo) | (u64::from(hi) << 32))),
                _ => None,
            }
        }
    }
}

/// The object's descriptor word `written` against the validated program's `validated`: the
/// feature flags are the same, and the version is the validated one or one the object writer
/// moves a descriptor to when it repacks the tables (`obj_startup::write_metadata_version`:
/// packed stack maps, delta line blocks, compact metadata, compact stack maps). The tables the
/// version selects are then decoded as the runtime reads them and compared with the validated
/// ones; the other tables it governs (literals, startup) are checked in V1.7d-b.
fn written_magic_ok(has_desc: bool, validated: u64, written: u64) -> bool {
    use crate::abi_names::tables::{
        PROGRAM_DESC_FLAG_MASK, PROGRAM_DESC_MAGIC_COMPACT_METADATA, PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS,
        PROGRAM_DESC_MAGIC_DELTA_PCLN, PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS,
    };
    let v = validated & !PROGRAM_DESC_FLAG_MASK;
    let w = written & !PROGRAM_DESC_FLAG_MASK;
    let upgrade = if has_desc
        && (w == PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS
            || w == PROGRAM_DESC_MAGIC_DELTA_PCLN
            || w == PROGRAM_DESC_MAGIC_COMPACT_METADATA
            || w == PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS)
    {
        true
    } else {
        false
    };
    if validated & PROGRAM_DESC_FLAG_MASK == written & PROGRAM_DESC_FLAG_MASK && (w == v || upgrade) {
        true
    } else {
        false
    }
}

/// `verify_object_tables`: the object bytes the driver wrote (`obj`) hold, at the symbols the
/// runtime reads, exactly the tables `verify_encoded` validated for `out`. V1.7d-a: the
/// descriptor magic, the stack-map table and the line table, each read in the form the
/// runtime reads it (`abi_names::desc_mode`, shared with `beamrt::program`). V1.7d-b: the code
/// section, its relocations and code symbols (`objcode`), the rodata tables, literal stream,
/// relro and relro relocations (`objdata`). `pre_glue`: for an executable's object, `out` is the
/// program with the driver's startup glue and `pre_glue` the validated program before it; the
/// object is also checked against `pre_glue` with the glue's appending and packing allowed.
/// The errors name the check; `objcode::verify_object_code` / `objdata::verify_object_data`
/// (and their `_appended` forms) give the first mismatching byte, row or symbol.
pub fn verify_object_tables(
    out: &crate::encode::CompiledProgram,
    pre_glue: Option<&crate::encode::CompiledProgram>,
    obj: &[u8],
) -> Result<(), crate::CompileError> {
    verify_tables(out, obj)?;
    code_data(out, obj, false)?;
    match pre_glue {
        Some(v) => code_data(v, obj, true),
        None => Ok(()),
    }
}

/// The code and data checks of `verify_object_tables`, with their errors.
fn code_data(out: &crate::encode::CompiledProgram, obj: &[u8], appended: bool) -> Result<(), crate::CompileError> {
    use super::objcode::CodeMismatch as C;
    use super::objdata::DataMismatch as D;
    match super::objcode::check_code(out, obj, appended) {
        Ok(()) => {}
        Err(C::Malformed) => return Err(verr("object: code section, relocations or symbols malformed")),
        Err(C::RelocCount) => return Err(verr("object: code relocation count differs")),
        Err(C::Reloc(_)) => return Err(verr("object: code relocation differs from the validated one")),
        Err(C::Symbol(_)) => return Err(verr("object: code symbol missing or not at its validated offset")),
        Err(_) => return Err(verr("object: code section differs from the validated code")),
    }
    match super::objdata::check_data(out, obj, appended) {
        Ok(()) => Ok(()),
        Err(D::Malformed) => Err(verr("object: data sections, relocations or symbols malformed")),
        Err(D::Missing(_)) => Err(verr("object: data symbol not defined exactly once")),
        Err(D::Table(_, _)) => Err(verr("object: table differs from the validated one")),
        Err(D::Header(_)) => Err(verr("object: table header word not the validated one or a writer rewrite")),
        Err(D::Packed(_)) => Err(verr("object: packed table does not decode to the validated one")),
        Err(D::LiteralStream) => Err(verr("object: literal stream does not decode")),
        Err(D::Literal(_)) => Err(verr("object: literal stream differs from the validated one")),
        Err(D::Relro(_)) => Err(verr("object: relro differs from the validated one")),
        Err(D::RelroReloc(_)) => Err(verr("object: relro relocation differs from the validated one")),
    }
}

/// The table checks of `verify_object_tables` (V1.7d-a).
fn verify_tables(out: &crate::encode::CompiledProgram, obj: &[u8]) -> Result<(), crate::CompileError> {
    use super::objfile::Find;
    // Objects without startup glue carry no program descriptor; the runtime then reads the
    // table by its own header only (the unversioned descriptor magic).
    let (obj_has_desc, word) = match super::objfile::locate(obj, crate::abi_names::PROGRAM_DESC_SYMBOL) {
        Find::Found(desc) => match (rd32(&desc.section, desc.offset), rd32(&desc.section, desc.offset + 4)) {
            (Some(lo), Some(hi)) => (true, u64::from(lo) | (u64::from(hi) << 32)),
            _ => return Err(verr("object: program descriptor truncated")),
        },
        Find::Absent => (false, implied_magic(out)),
        Find::Malformed => return Err(verr("object: program descriptor symbol malformed or not unique")),
    };
    let (has_desc, validated) = match validated_magic(out) {
        Some(w) => w,
        None => return Err(verr("validated program descriptor truncated")),
    };
    if obj_has_desc != has_desc || !written_magic_ok(has_desc, validated, word) {
        return Err(verr("object: descriptor magic is not the validated one or a writer upgrade of it"));
    }
    let magic = word & !crate::abi_names::tables::PROGRAM_DESC_FLAG_MASK;
    let mode = match crate::abi_names::desc_mode::desc_mode(magic) {
        Some(m) => m,
        None => return Err(verr("object: unknown program descriptor magic")),
    };
    let sm = match super::objfile::locate(obj, crate::abi::SYM_STACKMAP_TABLE) {
        Find::Found(l) => l,
        Find::Absent => return Err(verr("object: stack-map table not found")),
        Find::Malformed => return Err(verr("object: stack-map table symbol malformed or not unique")),
    };
    let table = &sm.section[sm.offset..];
    let extra = match rd32(table, 4) {
        Some(e) => e,
        None => return Err(verr("object: stack-map table truncated")),
    };
    let packed = crate::abi_names::desc_mode::packed_stack_maps(magic, &mode, extra);
    match decode_stack_maps(table, packed, mode.compact_stack_maps) {
        Some(rows) => {
            if same_stack_maps(&rows, &out.stack_maps) {
                verify_pcln(out, obj, &mode)
            } else {
                Err(verr("object: stack-map table differs from the validated one"))
            }
        }
        None => Err(verr("object: stack-map table does not decode")),
    }
}

// ---- Line table (`obj_pcln`) -----------------------------------------------------------------

use crate::abi::PclnEntry;
use crate::abi_names::tables::{
    COMPACT_PCLN, PACKED_PCLN, PAGED_PCLN, PCLN_BLOCK_BYTES, PCLN_DELTA_BLOCK, PCLN_INLINE_LIMIT, PCLN_LINE_BITS,
    PCLN_LINE_MASK, PCLN_PC_MASK,
};

/// The owner runs the runtime's packed line table must carry for `lines` (the outermost
/// module of the last row at each pc, one entry per change of module), as `obj_pcln` defines
/// them and `beamrt::pcln::PackedLines::owner` reads them.
pub fn owner_runs(lines: &[PclnEntry]) -> Vec<(u32, u32)> {
    let mut owners: Vec<(u32, u32)> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        let last_at_pc = if i + 1 >= lines.len() || lines[i + 1].pc_offset != lines[i].pc_offset { true } else { false };
        if last_at_pc {
            let mut outer = i;
            let mut depth = 1;
            let mut more = true;
            while depth < PCLN_INLINE_LIMIT && more {
                let parent = lines[outer].inline_parent;
                if parent >= 0 && (parent as usize) < lines.len() {
                    outer = parent as usize;
                } else {
                    more = false;
                }
                depth += 1;
            }
            let module = lines[outer].mod_atom;
            let n = owners.len();
            if n == 0 || owners[n - 1].1 != module {
                owners.push((lines[i].pc_offset, module));
            }
        }
        i += 1;
    }
    owners
}

/// Decode one delta block of `len` raw bytes (rows or function records).
fn delta_block(input: &[u8], rows_array: bool, len: usize) -> Option<Vec<u8>> {
    let enc = super::inflate::inflate_zlib(input, len)?;
    let mut out: Vec<u8> = Vec::new();
    out.resize(len, 0);
    let mut at = 0;
    let end = enc.len();
    let mut ok = true;
    if rows_array {
        if len % 4 != 0 {
            return None;
        }
        let n = len / 4;
        let mut pc: u32 = 0;
        let mut r = 0;
        while r < n && ok {
            match uleb(&enc, &mut at, end) {
                Some(d) => {
                    if d > PCLN_PC_MASK {
                        ok = false;
                    } else {
                        pc = (pc + d) & PCLN_PC_MASK;
                        put32(&mut out, r * 4, pc << PCLN_LINE_BITS);
                    }
                }
                None => ok = false,
            }
            r += 1;
        }
        r = 0;
        while r < n && ok {
            match (uleb(&enc, &mut at, end), rd32(&out, r * 4)) {
                (Some(line), Some(word)) => {
                    if line > PCLN_LINE_MASK {
                        ok = false;
                    } else {
                        put32(&mut out, r * 4, word | line);
                    }
                }
                _ => ok = false,
            }
            r += 1;
        }
    } else {
        if len % 16 != 0 {
            return None;
        }
        let n = len / 16;
        let mut column = 0;
        while column < 4 && ok {
            ok = function_column(&enc, &mut at, end, &mut out, n, column);
            column += 1;
        }
    }
    if ok && at == end {
        Some(out)
    } else {
        None
    }
}

/// One column of delta-coded function records (column 3, the arity word, is stored as is).
fn function_column(enc: &[u8], at: &mut usize, end: usize, out: &mut [u8], n: usize, column: usize) -> bool {
    let mut previous: u32 = 0;
    let mut ok = true;
    let mut r = 0;
    while r < n && ok {
        match uleb(enc, at, end) {
            Some(token) => {
                let value = if column == 3 {
                    token
                } else {
                    let delta = (token >> 1) ^ 0u32.wrapping_sub(token & 1);
                    previous = previous.wrapping_add(delta);
                    previous
                };
                put32(out, r * 16 + column * 4, value);
            }
            None => ok = false,
        }
        r += 1;
    }
    ok
}

fn put32(b: &mut [u8], at: usize, v: u32) {
    if at + 4 <= b.len() {
        b[at] = v as u8;
        b[at + 1] = (v >> 8) as u8;
        b[at + 2] = (v >> 16) as u8;
        b[at + 3] = (v >> 24) as u8;
    }
}

/// Decode a packed line table: the four arrays (directory, rows, functions, parents)
/// concatenated, the module list and the owner runs.
struct PackedLines {
    arrays: Vec<u8>,
    modules: Vec<u8>,
    owners: Vec<(u32, u32)>,
    count: u32,
    pages: u32,
    functions: u32,
    parents: u32,
}

fn decode_packed_pcln(t: &[u8], delta_allowed: bool) -> Option<PackedLines> {
    let count = rd32(t, 0)?;
    let extra = rd32(t, 4)?;
    if extra & (COMPACT_PCLN | PAGED_PCLN) != PACKED_PCLN {
        return None;
    }
    let module_count = (extra & !(COMPACT_PCLN | PAGED_PCLN)) as usize;
    let (payload_offset, payload_len) = (rd32(t, 8)? as usize, rd32(t, 12)? as usize);
    let (pages, functions, parents, owner_count) = (rd32(t, 16)?, rd32(t, 20)?, rd32(t, 24)?, rd32(t, 28)? as usize);
    if pages == 0 || payload_len == 0 {
        return None;
    }
    let lengths = [
        (pages as usize).checked_add(1)?.checked_mul(4)?,
        (count as usize).checked_mul(4)?,
        (functions as usize).checked_mul(16)?,
        (parents as usize).checked_mul(8)?,
    ];
    let modules_at = 32;
    let owners_at = modules_at + module_count.checked_mul(4)?;
    let blocks_at = owners_at + owner_count.checked_mul(8)?;
    let mut block_count = 0;
    let mut a = 0;
    while a < 4 {
        block_count += lengths[a].div_ceil(PCLN_BLOCK_BYTES);
        a += 1;
    }
    let prefix = blocks_at + block_count.checked_mul(12)?;
    if payload_offset < prefix || payload_offset.checked_add(payload_len)? > t.len() {
        return None;
    }
    let payload = &t[payload_offset..payload_offset + payload_len];
    let mut arrays: Vec<u8> = Vec::new();
    let mut ok = true;
    let mut block = 0;
    a = 0;
    while a < 4 && ok {
        let n = lengths[a].div_ceil(PCLN_BLOCK_BYTES);
        let mut j = 0;
        while j < n && ok {
            let len = core::cmp::min(PCLN_BLOCK_BYTES, lengths[a] - j * PCLN_BLOCK_BYTES);
            match pcln_block(t, blocks_at + block * 12, payload, a, len, delta_allowed) {
                Some(bytes) => arrays.extend_from_slice(&bytes),
                None => ok = false,
            }
            block += 1;
            j += 1;
        }
        a += 1;
    }
    let mut owners = Vec::with_capacity(owner_count);
    let mut o = 0;
    while o < owner_count && ok {
        match (rd32(t, owners_at + o * 8), rd32(t, owners_at + o * 8 + 4)) {
            (Some(pc), Some(m)) => owners.push((pc, m)),
            _ => ok = false,
        }
        o += 1;
    }
    if ok {
        Some(PackedLines { arrays, modules: t[modules_at..owners_at].to_vec(), owners, count, pages, functions, parents })
    } else {
        None
    }
}

/// One block of array `a` (`len` raw bytes): zlib or delta coded; an indexed array's block
/// records its first row (the runtime's lookup partitions on it), the others record 0.
fn pcln_block(t: &[u8], at: usize, payload: &[u8], a: usize, len: usize, delta_allowed: bool) -> Option<Vec<u8>> {
    let off = rd32(t, at)? as usize;
    let len_word = rd32(t, at + 4)?;
    let first_row = rd32(t, at + 8)?;
    let clen = (len_word & !PCLN_DELTA_BLOCK) as usize;
    if off.checked_add(clen)? > payload.len() {
        return None;
    }
    let input = &payload[off..off + clen];
    let bytes = if len_word & PCLN_DELTA_BLOCK != 0 {
        if !delta_allowed || !(a == 1 || a == 2) {
            return None;
        }
        delta_block(input, a == 1, len)?
    } else {
        let out = super::inflate::inflate_zlib(input, len)?;
        if out.len() != len {
            return None;
        }
        out
    };
    let want_first = if a == 2 || a == 3 { rd32(&bytes, 0)? } else { 0 };
    if first_row == want_first {
        Some(bytes)
    } else {
        None
    }
}

/// Byte range of the validated line table in `out.rodata` (empty if absent).
fn pcln_range(out: &crate::encode::CompiledProgram) -> (usize, usize) {
    match super::lits::table_range(out, crate::abi::SYM_PCLN_TABLE) {
        Some(r) => r,
        None => (0, 0),
    }
}

/// The line table written in `obj` is the validated one: byte-identical to the table in
/// `out` when not repacked, or a packed table whose decoded arrays and modules are exactly the
/// validated table's, with the owner runs of `out.pcln`.
fn verify_pcln(
    out: &crate::encode::CompiledProgram,
    obj: &[u8],
    mode: &crate::abi_names::desc_mode::DescMode,
) -> Result<(), crate::CompileError> {
    use crate::abi_names::desc_mode::PclnForm;
    let (wa, wb) = pcln_range(out);
    let want: &[u8] = &out.rodata[wa..wb];
    if want.len() < 20 {
        return Err(verr("validated line table not found"));
    }
    let got = match super::objfile::locate(obj, crate::abi::SYM_PCLN_TABLE) {
        super::objfile::Find::Found(l) => l,
        super::objfile::Find::Absent => return Err(verr("object: line table not found")),
        super::objfile::Find::Malformed => return Err(verr("object: line table symbol malformed or not unique")),
    };
    let t = &got.section[got.offset..];
    let extra = match rd32(t, 4) {
        Some(e) => e,
        None => return Err(verr("object: line table truncated")),
    };
    let delta = match crate::abi_names::desc_mode::pcln_form(mode, extra) {
        None => return Err(verr("object: line table does not match the program descriptor")),
        Some(PclnForm::Packed { delta }) => delta,
        Some(_) => {
            // Compact or flat rows are read as written: they must be the validated bytes.
            let same = if t.len() >= want.len() && same_bytes(&t[..want.len()], want) { true } else { false };
            return if same { Ok(()) } else { Err(verr("object: line table differs from the validated one")) };
        }
    };
    let p = match decode_packed_pcln(t, delta) {
        Some(p) => p,
        None => return Err(verr("object: packed line table does not decode")),
    };
    // The validated (paged compact) table: header, index, page header, arrays, modules.
    let want_extra = rd32(want, 4).unwrap_or(0);
    let ok = rd32(want, 0) == Some(p.count)
        && want_extra & !(COMPACT_PCLN | PAGED_PCLN) == (p.modules.len() / 4) as u32
        && want_extra & (COMPACT_PCLN | PAGED_PCLN) == COMPACT_PCLN | PAGED_PCLN
        && rd32(want, 8) == Some(p.functions)
        && rd32(want, 12) == Some(p.parents)
        && rd32(want, 16) == Some(p.pages)
        && 20 + p.arrays.len() + p.modules.len() == want.len()
        && same_bytes(&want[20..20 + p.arrays.len()], &p.arrays)
        && same_bytes(&want[20 + p.arrays.len()..], &p.modules)
        && same_owners(&p.owners, &owner_runs(&out.pcln));
    if ok {
        Ok(())
    } else {
        Err(verr("object: packed line table differs from the validated one"))
    }
}

fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    a == b
}

fn same_owners(a: &[(u32, u32)], b: &[(u32, u32)]) -> bool {
    a == b
}
