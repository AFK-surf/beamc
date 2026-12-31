//! Borrowed views of the compiler's compact line tables.

use beamc_core::abi_names::tables::{
    PackedPclnHeader, PclnBlock, PclnFunction, PclnIndexHeader, PclnLine, PclnOwner,
    PclnPageHeader, PclnParent, TableHeader, COMPACT_PCLN, PAGED_PCLN, PCLN_BLOCK_BYTES,
    PCLN_DELTA_BLOCK, PCLN_LINE_BITS, PCLN_LINE_MASK, PCLN_PAGE_SHIFT, PCLN_PC_MASK,
};
use core::mem::{offset_of, size_of};
use core::slice;
use std::sync::OnceLock;

use crate::gc::{Frame, PclnTable};
use crate::stackmap::read_uleb128;

pub(crate) enum CompactLines {
    Legacy(&'static [PclnLine]),
    Paged {
        starts: &'static [u32],
        rows: &'static [u32],
    },
}

impl CompactLines {
    /// Return the number of rows whose PC is at most `offset`.
    pub(crate) fn partition_at(&self, offset: u32) -> usize {
        match self {
            Self::Legacy(rows) => rows.partition_point(|row| row.pc_offset <= offset),
            Self::Paged { starts, rows } => {
                let page = (offset >> PCLN_PAGE_SHIFT) as usize;
                let Some(&[first, end]) = starts.get(page..page + 2) else {
                    return rows.len();
                };
                let first = first as usize;
                // Set every line bit so all rows at the same PC are included,
                // even when their source lines are in descending order.
                let key = ((offset & PCLN_PC_MASK) << PCLN_LINE_BITS) | PCLN_LINE_MASK;
                first + rows[first..end as usize].partition_point(|word| *word <= key)
            }
        }
    }

    pub(crate) fn line(&self, index: usize) -> Option<u32> {
        match self {
            Self::Legacy(rows) => rows.get(index).map(|row| row.line),
            Self::Paged { rows, .. } => rows.get(index).map(|word| *word & PCLN_LINE_MASK),
        }
    }
}

/// `header` must point to a complete aligned compiler-emitted compact line
/// table that lives for the process lifetime. `paged` comes from the validated
/// program descriptor version.
pub(crate) unsafe fn read_compact(
    header: *const TableHeader,
    paged: bool,
) -> Result<(PclnTable, &'static [u32]), &'static str> {
    let index = header.add(1).cast::<PclnIndexHeader>();
    let count = (*header).count as usize;
    let extra = (*header).extra;
    let (lines, functions_ptr, count_mask) = if paged {
        let page_header = index.add(1).cast::<PclnPageHeader>();
        let pages = (*page_header).page_count;
        if pages == 0 || pages > (u32::MAX >> PCLN_PAGE_SHIFT) + 1 {
            return Err("bad paged line table page count");
        }
        let starts = slice::from_raw_parts(page_header.add(1).cast::<u32>(), pages as usize + 1);
        if starts.first() != Some(&0) || starts.last() != Some(&(*header).count) {
            return Err("bad paged line table directory bounds");
        }
        let rows = slice::from_raw_parts(starts.as_ptr().add(starts.len()), count);
        (
            CompactLines::Paged { starts, rows },
            rows.as_ptr().add(count).cast::<PclnFunction>(),
            !(COMPACT_PCLN | PAGED_PCLN),
        )
    } else {
        let rows = slice::from_raw_parts(index.add(1).cast::<PclnLine>(), count);
        (
            CompactLines::Legacy(rows),
            rows.as_ptr().add(count).cast::<PclnFunction>(),
            !COMPACT_PCLN,
        )
    };
    let functions = slice::from_raw_parts(functions_ptr, (*index).function_count as usize);
    let parents = slice::from_raw_parts(
        functions.as_ptr().add(functions.len()).cast::<PclnParent>(),
        (*index).parent_count as usize,
    );
    let modules = slice::from_raw_parts(
        parents.as_ptr().add(parents.len()).cast::<u32>(),
        (extra & count_mask) as usize,
    );
    Ok((PclnTable::Compact { lines, functions, parents }, modules))
}

type BlockCache = Box<[OnceLock<Box<[u8]>>]>;

pub(crate) struct PackedLines {
    owners: &'static [PclnOwner],
    blocks: [&'static [PclnBlock]; 4],
    lengths: [usize; 4],
    payload: &'static [u8],
    cache: [BlockCache; 4],
}

#[derive(Clone, Copy)]
enum Array {
    Directory,
    Rows,
    Functions,
    Parents,
}

fn word(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(at..)?.first_chunk()?))
}

pub(crate) fn inflate(input: &[u8], output: &mut [u8]) -> Option<usize> {
    let mut inflater = zlib_rs::Inflate::new(true, 15);
    let status = inflater
        .decompress(input, output, zlib_rs::InflateFlush::Finish)
        .ok()?;
    if status != zlib_rs::Status::StreamEnd || inflater.total_in() as usize != input.len() {
        return None;
    }
    Some(inflater.total_out() as usize)
}

#[cold]
#[inline(never)]
fn decode_delta_block(
    array: Array,
    compressed: &[u8],
    scratch: &mut Vec<u8>,
    output: &mut [u8],
) -> Option<()> {
    scratch.resize(output.len() + 1, 0);
    let length = inflate(compressed, scratch)?;
    if length > output.len() {
        return None;
    }
    let mut input = scratch.get(..length)?;
    match array {
        Array::Rows => {
            let (rows, []) = output.as_chunks_mut::<4>() else { return None };
            let mut pc = 0;
            for row in rows.iter_mut() {
                let delta = read_uleb128(&mut input)?;
                if delta > PCLN_PC_MASK {
                    return None;
                }
                pc = (pc + delta) & PCLN_PC_MASK;
                *row = (pc << PCLN_LINE_BITS).to_le_bytes();
            }
            for row in rows {
                let line = read_uleb128(&mut input)?;
                if line > PCLN_LINE_MASK {
                    return None;
                }
                *row = (u32::from_le_bytes(*row) | line).to_le_bytes();
            }
        }
        Array::Functions => {
            let (rows, []) = output.as_chunks_mut::<{ size_of::<PclnFunction>() }>() else { return None };
            for column in [0, 4, 8, 12] {
                let mut previous = 0u32;
                for row in rows.iter_mut() {
                    let token = read_uleb128(&mut input)?;
                    let value = if column == offset_of!(PclnFunction, arity) {
                        token
                    } else {
                        let delta = (token >> 1) ^ 0u32.wrapping_sub(token & 1);
                        previous = previous.wrapping_add(delta);
                        previous
                    };
                    row[column..column + 4].copy_from_slice(&value.to_le_bytes());
                }
            }
        }
        Array::Directory | Array::Parents => return None,
    }
    input.is_empty().then_some(())
}

fn partition(
    mut start: usize,
    mut end: usize,
    mut keeps: impl FnMut(usize) -> Option<bool>,
) -> Option<usize> {
    while start < end {
        let mid = start + (end - start) / 2;
        if keeps(mid)? {
            start = mid + 1;
        } else {
            end = mid;
        }
    }
    Some(start)
}

impl PackedLines {
    /// A predecessor run has exactly the same extent as the corresponding line
    /// rows. The code map checks the return PC against the image's code bounds.
    pub(crate) fn owner(&self, off: u32) -> Option<u32> {
        let i = self
            .owners
            .partition_point(|owner| owner.pc <= off)
            .checked_sub(1)?;
        Some(self.owners[i].mod_atom)
    }

    fn block(&self, array: Array, index: usize) -> Option<&[u8]> {
        let slot_index = array as usize;
        let slot = self.cache[slot_index].get(index)?;
        if let Some(buf) = slot.get() {
            return Some(buf.as_ref());
        }
        #[cfg(test)]
        tests::BLOCK_READS.with(|reads| reads.set(reads.get() + 1));
        let block = self.blocks[slot_index].get(index)?;
        let start = block.offset as usize;
        let compressed_len = (block.len & !PCLN_DELTA_BLOCK) as usize;
        let end = start.checked_add(compressed_len)?;
        let input = self.payload.get(start..end)?;
        let len = (self.lengths[slot_index] - index * PCLN_BLOCK_BYTES).min(PCLN_BLOCK_BYTES);
        let decoded = crate::account::allocations::shared(|| {
            let mut decoded = vec![0u8; len + 1];
            if block.len & PCLN_DELTA_BLOCK != 0 {
                let mut scratch = Vec::new();
                decode_delta_block(array, input, &mut scratch, &mut decoded[..len])?;
            } else if inflate(input, &mut decoded)? != len {
                return None;
            }
            decoded.truncate(len);
            Some(decoded.into_boxed_slice())
        })?;
        let _ = slot.set(decoded);
        slot.get().map(Box::as_ref)
    }

    fn word_at(&self, array: Array, index: usize) -> Option<u32> {
        let offset = index * size_of::<u32>();
        word(
            self.block(array, offset / PCLN_BLOCK_BYTES)?,
            offset % PCLN_BLOCK_BYTES,
        )
    }

    pub(crate) fn partition_at(&self, off: u32) -> Option<usize> {
        let page = (off >> PCLN_PAGE_SHIFT) as usize;
        let row_count = self.lengths[Array::Rows as usize] / size_of::<u32>();
        let pages = self.lengths[Array::Directory as usize] / size_of::<u32>() - 1;
        if page >= pages {
            return Some(row_count);
        }
        let start = self.word_at(Array::Directory, page)? as usize;
        let end = self.word_at(Array::Directory, page + 1)? as usize;
        if start > end || end > row_count {
            return None;
        }
        let key = ((off & PCLN_PC_MASK) << PCLN_LINE_BITS) | PCLN_LINE_MASK;
        partition(start, end, |i| Some(self.word_at(Array::Rows, i)? <= key))
    }

    fn find_record(&self, array: Array, row: u32, width: usize) -> Option<&[u8]> {
        let index = self.blocks[array as usize]
            .partition_point(|b| b.first_row <= row)
            .checked_sub(1)?;
        let block = self.block(array, index)?;
        let record = partition(0, block.len() / width, |i| {
            Some(word(block, i * width)? <= row)
        })?
        .checked_sub(1)?;
        block.get(record * width..(record + 1) * width)
    }

    pub(crate) fn line(&self, index: usize) -> Option<(Frame, i32)> {
        let line = self.word_at(Array::Rows, index)? & PCLN_LINE_MASK;
        let row = u32::try_from(index).ok()?;
        let function = self.find_record(Array::Functions, row, size_of::<PclnFunction>())?;
        let arity = offset_of!(PclnFunction, arity);
        let frame = Frame {
            module: word(function, offset_of!(PclnFunction, mod_atom))?,
            function: word(function, offset_of!(PclnFunction, fun_atom))?,
            arity: u16::from_le_bytes(*function.get(arity..)?.first_chunk()?),
            line,
        };
        // An absent parent is normal. A present block that cannot be decoded
        // invalidates the frame rather than silently omitting its inline chain.
        let parent = if self.blocks[Array::Parents as usize]
            .first()
            .is_some_and(|block| block.first_row <= row)
        {
            let record = self.find_record(Array::Parents, row, size_of::<PclnParent>())?;
            if word(record, offset_of!(PclnParent, row))? == row {
                word(record, offset_of!(PclnParent, parent))? as i32
            } else {
                -1
            }
        } else {
            -1
        };
        Some((frame, parent))
    }
}

/// The compiler-owned table prefix and payload must be mapped for the process
/// lifetime. Building a view reads only the header, leaving payload pages cold.
pub(crate) unsafe fn read_packed(
    header: *const TableHeader,
    delta_format: bool,
) -> Result<(PackedLines, &'static [u32]), &'static str> {
    let packed = &*header.add(1).cast::<PackedPclnHeader>();
    let pages = packed.page_count as usize;
    if pages == 0 || pages > ((u32::MAX >> PCLN_PAGE_SHIFT) as usize + 1) {
        return Err("bad packed line table page count");
    }
    let lengths = [
        (pages + 1) * size_of::<u32>(),
        (*header).count as usize * size_of::<u32>(),
        packed.function_count as usize * size_of::<PclnFunction>(),
        packed.parent_count as usize * size_of::<PclnParent>(),
    ];
    let counts = lengths.map(|len| len.div_ceil(PCLN_BLOCK_BYTES));
    let module_count = ((*header).extra & !(COMPACT_PCLN | PAGED_PCLN)) as usize;
    let owner_count = packed.owner_count as usize;
    let block_count: usize = counts.iter().sum();
    let prefix_len = size_of::<TableHeader>()
        + size_of::<PackedPclnHeader>()
        + module_count * size_of::<u32>()
        + owner_count * size_of::<PclnOwner>()
        + block_count * size_of::<PclnBlock>();
    if (packed.payload_offset as usize) < prefix_len || packed.payload_len == 0 {
        return Err("bad packed line table payload bounds");
    }

    let modules_ptr = header
        .add(1)
        .cast::<PackedPclnHeader>()
        .add(1)
        .cast::<u32>();
    let modules = slice::from_raw_parts(modules_ptr, module_count);
    let owners_ptr = modules_ptr.add(module_count).cast::<PclnOwner>();
    let owners = slice::from_raw_parts(owners_ptr, owner_count);
    let directory =
        slice::from_raw_parts(owners_ptr.add(owner_count).cast::<PclnBlock>(), block_count);
    if !delta_format && directory.iter().any(|block| block.len & PCLN_DELTA_BLOCK != 0) {
        return Err("delta line blocks require a delta line table descriptor");
    }
    let mut pos = 0;
    let blocks = counts.map(|count| {
        let range = &directory[pos..pos + count];
        pos += count;
        range
    });
    let payload = slice::from_raw_parts(
        header.cast::<u8>().add(packed.payload_offset as usize),
        packed.payload_len as usize,
    );
    let cache = counts.map(|count| {
        let mut slots = Vec::with_capacity(count);
        slots.resize_with(count, OnceLock::new);
        slots.into_boxed_slice()
    });
    Ok((
        PackedLines {
            owners,
            blocks,
            lengths,
            payload,
            cache,
        },
        modules,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::stackmap::StaticStackMaps;
    use beamc_core::abi_names::tables::PACKED_PCLN;

    thread_local! {
        pub(super) static BLOCK_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    fn compress(input: &[u8]) -> Vec<u8> {
        let mut codec = zlib_rs::Deflate::new(1, true, 15);
        let mut output = vec![0; zlib_rs::compress_bound(input.len())];
        assert_eq!(
            codec.compress(input, &mut output, zlib_rs::DeflateFlush::Finish),
            Ok(zlib_rs::Status::StreamEnd)
        );
        output.truncate(codec.total_out() as usize);
        output
    }

    fn packed_fixture(damaged: bool, delta: bool) -> (PackedLines, &'static [u32]) {
        // The duplicate PC is split across row blocks. Its inline chain
        // crosses back into the preceding block and through a second parent.
        let count = PCLN_BLOCK_BYTES / size_of::<u32>() + 1;
        let mut rows = Vec::new();
        for i in 0..count {
            let line: u32 = if i + 1 == count { 3 } else { 7 };
            rows.extend_from_slice(&(line | (8 << PCLN_LINE_BITS)).to_le_bytes());
        }
        let mut functions = Vec::new();
        for (first_row, mod_atom) in [(0, 5), (1, 6), (count as u32 - 1, 7)] {
            PclnFunction {
                first_row,
                mod_atom,
                fun_atom: 19,
                arity: 2,
                reserved: 0,
            }
            .write_to(&mut functions);
        }
        let mut parents = Vec::new();
        PclnParent { row: 1, parent: 0 }.write_to(&mut parents);
        PclnParent {
            row: count as u32 - 1,
            parent: 1,
        }
        .write_to(&mut parents);
        let starts = [0u32, count as u32];
        let directory: Vec<_> = starts.into_iter().flat_map(u32::to_le_bytes).collect();
        let mut block_records = Vec::new();
        let mut payload = Vec::new();
        for (array, raw) in [directory.as_slice(), &rows, &functions, &parents].into_iter().enumerate() {
            for chunk in raw.chunks(PCLN_BLOCK_BYTES) {
                let transformed = delta && array == Array::Rows as usize;
                let output = if transformed {
                    let n = chunk.len() / 4;
                    let mut bytes = vec![0; n];
                    bytes[0] = 8;
                    bytes.resize(n * 2, if n == 1 { 3 } else { 7 });
                    compress(&bytes)
                } else {
                    compress(chunk)
                };
                let flag = if transformed { PCLN_DELTA_BLOCK } else { 0 };
                PclnBlock {
                    offset: payload.len() as u32,
                    len: output.len() as u32 | flag,
                    first_row: word(chunk, 0).expect("test checkpoint"),
                }
                .write_to(&mut block_records);
                payload.extend_from_slice(&output);
            }
        }
        if damaged {
            payload[0] ^= 0xff;
        }
        let offset = size_of::<TableHeader>()
            + size_of::<PackedPclnHeader>()
            + size_of::<u32>()
            + size_of::<PclnOwner>()
            + block_records.len();
        let mut bytes = Vec::new();
        TableHeader {
            count: count as u32,
            extra: PACKED_PCLN | 1,
        }
        .write_to(&mut bytes);
        PackedPclnHeader {
            payload_offset: offset as u32,
            payload_len: payload.len() as u32,
            page_count: 1,
            function_count: 3,
            parent_count: 2,
            owner_count: 1,
        }
        .write_to(&mut bytes);
        bytes.extend_from_slice(&5u32.to_le_bytes());
        PclnOwner { pc: 8, mod_atom: 5 }.write_to(&mut bytes);
        bytes.extend_from_slice(&block_records);
        bytes.extend_from_slice(&payload);
        bytes.resize(bytes.len().next_multiple_of(size_of::<u32>()), 0);
        let (words, remainder) = bytes.as_chunks::<{ size_of::<u32>() }>();
        assert!(remainder.is_empty());
        let aligned: Vec<_> = words.iter().copied().map(u32::from_le_bytes).collect();
        let header = Vec::leak(aligned).as_ptr().cast::<TableHeader>();
        if delta {
            assert!(unsafe { read_packed(header, false) }.is_err());
        }
        unsafe { read_packed(header, delta) }.expect("valid packed prefix")
    }

    fn register_fixture(lines: PackedLines) -> usize {
        let code = Box::leak(Box::new([0u8; 64]));
        let base = code.as_ptr() as usize;
        crate::gc::register_static_code_module(
            base,
            code.len(),
            StaticStackMaps::Flat {
                rows: &[],
                roots: &[],
            },
            PclnTable::Packed(Box::new(lines)),
        );
        base
    }

    #[test]
    fn packed_duplicate_pc_across_blocks_keeps_last_row_and_inline_chain() {
        let (lines, modules) = packed_fixture(false, true);
        assert_eq!(modules, [5]);
        let base = register_fixture(lines);
        let frames = crate::gc::symbolize(&[base + 8, base + 9]);
        let names: Vec<_> = frames
            .iter()
            .map(|frame| (frame.module, frame.line))
            .collect();
        assert_eq!(names, [(7, 3), (6, 7), (5, 7)]);
        assert_eq!(crate::program::module_at(base + 8), None);
        assert_eq!(
            crate::program::module_at(base + 9),
            Some(crate::term::Eterm::from_atom(5))
        );
        assert_eq!(
            crate::program::module_at(base + 64),
            Some(crate::term::Eterm::from_atom(5))
        );
        assert_eq!(crate::program::module_at(base + 65), None);
    }

    #[test]
    fn load_nif_owner_lookup_does_not_read_compressed_line_blocks() {
        let (lines, _) = packed_fixture(true, false);
        let base = register_fixture(lines);
        assert!(crate::gc::symbolize(&[base + 9]).is_empty());
        let attempted = BLOCK_READS.with(|reads| reads.replace(0));
        assert!(attempted > 0);
        assert_eq!(
            crate::program::module_at(base + 9),
            Some(crate::term::Eterm::from_atom(5))
        );
        assert_eq!(BLOCK_READS.with(std::cell::Cell::get), 0);
    }

    #[test]
    fn packed_blocks_cache_after_first_decode() {
        let (lines, _) = packed_fixture(false, true);
        let base = register_fixture(lines);
        BLOCK_READS.with(|reads| reads.set(0));
        let first = crate::gc::symbolize(&[base + 9]);
        assert!(!first.is_empty());
        let first_reads = BLOCK_READS.with(|reads| reads.replace(0));
        assert!(first_reads > 0, "cold lookup must decode packed blocks");
        let second = crate::gc::symbolize(&[base + 9]);
        assert_eq!(second, first);
        assert_eq!(
            BLOCK_READS.with(std::cell::Cell::get),
            0,
            "warm lookup must hit OnceLock block cache without re-inflating"
        );
    }

    #[test]
    fn compressed_block_requires_exact_output_and_input() {
        let (mut lines, _) = packed_fixture(false, false);
        let orig = &lines.blocks[Array::Directory as usize][0];
        for length in [orig.len - 1, orig.len + 1, u32::MAX] {
            lines.blocks[Array::Directory as usize] = Box::leak(Box::new([PclnBlock {
                offset: orig.offset,
                len: length,
                first_row: orig.first_row,
            }]));
            assert_eq!(lines.partition_at(8), None);
        }
        lines.blocks[Array::Directory as usize] = std::slice::from_ref(orig);
        lines.lengths[Array::Rows as usize] -= size_of::<u32>();
        assert_eq!(lines.line(PCLN_BLOCK_BYTES / size_of::<u32>()), None);
    }

    #[test]
    fn delta_functions_restore_columns_and_reject_inexact_streams() {
        // First row 0, 129; module 5, 4; function u32::MAX, 0; arity 2, 3.
        let tokens = [0, 0x82, 2, 10, 1, 1, 2, 2, 3];
        let mut output = [0; 2 * size_of::<PclnFunction>()];
        let mut scratch = Vec::new();
        let compressed = compress(&tokens);
        assert_eq!(decode_delta_block(Array::Functions, &compressed, &mut scratch, &mut output), Some(()));
        assert_eq!(
            output.as_chunks::<4>().0.iter().copied().map(u32::from_le_bytes).collect::<Vec<_>>(),
            [0, 5, u32::MAX, 2, 129, 4, 0, 3],
        );
        let mut trailing = tokens.to_vec();
        trailing.push(0);
        for bad in [&tokens[..tokens.len() - 1], trailing.as_slice(), &[0; 33]] {
            assert_eq!(decode_delta_block(Array::Functions, &compress(bad), &mut scratch, &mut output), None);
        }
    }

    #[test]
    fn paged_predecessors_match_legacy_through_page_boundaries() {
        const PAGE: u32 = 1 << PCLN_PAGE_SHIFT;
        let legacy = CompactLines::Legacy(&[
            PclnLine {
                pc_offset: 8,
                line: 9,
            },
            PclnLine {
                pc_offset: 8,
                line: 3,
            },
            PclnLine {
                pc_offset: PAGE - 1,
                line: 7,
            },
            PclnLine {
                pc_offset: PAGE,
                line: 0,
            },
            PclnLine {
                pc_offset: 3 * PAGE + 12,
                line: PCLN_LINE_MASK,
            },
        ]);
        let paged = CompactLines::Paged {
            starts: &[0, 3, 4, 4, 5],
            rows: &[
                (8 << PCLN_LINE_BITS) | 9,
                (8 << PCLN_LINE_BITS) | 3,
                ((PAGE - 1) << PCLN_LINE_BITS) | 7,
                0,
                (12 << PCLN_LINE_BITS) | PCLN_LINE_MASK,
            ],
        };
        for offset in (0..=4 * PAGE).chain([u32::MAX]) {
            let partition = paged.partition_at(offset);
            assert_eq!(partition, legacy.partition_at(offset), "PC {offset}");
            if let Some(index) = partition.checked_sub(1) {
                assert_eq!(paged.line(index), legacy.line(index), "row {index}");
            }
        }
        assert_eq!(paged.partition_at(8), 2);
        assert_eq!(paged.line(5), None);
    }
}
