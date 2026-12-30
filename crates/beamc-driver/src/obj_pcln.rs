//! Store line-table arrays as independently compressed blocks at the end of rodata.

use std::io::Write;
use std::mem::{offset_of, size_of};

use beamc_core::abi::{PclnEntry, SYM_PCLN_TABLE};
use beamc_core::abi_names::tables::{
    PackedPclnHeader, PclnBlock, PclnFunction, PclnIndexHeader, PclnOwner, PclnPageHeader,
    PclnParent, TableHeader, COMPACT_PCLN, PACKED_PCLN, PAGED_PCLN, PCLN_BLOCK_BYTES,
    PCLN_DELTA_BLOCK, PCLN_INLINE_LIMIT, PCLN_LINE_BITS, PCLN_LINE_MASK, PCLN_PC_MASK,
};
use beamc_core::encode::{CompiledProgram, DefinedSymbol, SymSection};
use flate2::{write::ZlibEncoder, Compression};

use crate::obj_startup::leb128;

// Keep neighboring hot sections out of the fault-around window on startup.
const PAYLOAD_GUARD: usize = 64 * 1024;
const MIN_SAVING: usize = 1024;

pub(crate) struct PackedPcln {
    start: usize,
    end: usize,
    prefix: Vec<u8>,
    payload: Vec<u8>,
    pub(crate) has_delta_blocks: bool,
}

#[derive(Clone, Copy)]
enum DeltaEncoding {
    Rows,
    Functions,
}

impl DeltaEncoding {
    fn encode(self, raw: &[u8], encoded: &mut Vec<u8>) {
        encoded.clear();
        match self {
            Self::Rows => {
                let mut previous = 0;
                for row in raw.as_chunks::<4>().0 {
                    let pc = u32::from_le_bytes(*row) >> PCLN_LINE_BITS;
                    leb128(pc.wrapping_sub(previous) & PCLN_PC_MASK, encoded);
                    previous = pc;
                }
                for row in raw.as_chunks::<4>().0 {
                    leb128(u32::from_le_bytes(*row) & PCLN_LINE_MASK, encoded);
                }
            }
            Self::Functions => {
                for column in [0, 4, 8, 12] {
                    let mut previous = 0;
                    for row in raw.as_chunks::<{ size_of::<PclnFunction>() }>().0 {
                        let value = word(row, column).expect("complete PCLN function record");
                        let token = if column == offset_of!(PclnFunction, arity) {
                            value
                        } else {
                            let delta = value.wrapping_sub(previous);
                            previous = value;
                            (delta << 1) ^ ((delta as i32 >> 31) as u32)
                        };
                        leb128(token, encoded);
                    }
                }
            }
        }
    }
}

fn owner_runs(lines: &[PclnEntry]) -> Vec<PclnOwner> {
    let mut owners = Vec::<PclnOwner>::new();
    for (i, line) in lines.iter().enumerate() {
        if lines
            .get(i + 1)
            .is_some_and(|next| next.pc_offset == line.pc_offset)
        {
            continue;
        }
        let mut outer = line;
        for _ in 1..PCLN_INLINE_LIMIT {
            let Ok(parent) = usize::try_from(outer.inline_parent) else {
                break;
            };
            let Some(parent) = lines.get(parent) else {
                break;
            };
            outer = parent;
        }
        if owners
            .last()
            .is_none_or(|previous| previous.mod_atom != outer.mod_atom)
        {
            owners.push(PclnOwner {
                pc: line.pc_offset,
                mod_atom: outer.mod_atom,
            });
        }
    }
    owners
}

fn word(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(at..)?.first_chunk()?))
}

impl PackedPcln {
    pub(crate) fn compress(p: &CompiledProgram, level: Compression, allow_delta: bool) -> Option<Self> {
        let symbol = p
            .symbols
            .iter()
            .find(|s| s.name == SYM_PCLN_TABLE && s.section == SymSection::Rodata)?;
        let start = symbol.offset as usize;
        let size = symbol.size as usize;
        if size < 2 * PAYLOAD_GUARD + MIN_SAVING {
            return None;
        }
        let bytes = p.rodata.get(start..start + size)?;
        let end = (start + size).next_multiple_of(8);
        let flags = COMPACT_PCLN | PAGED_PCLN;
        let extra = word(bytes, offset_of!(TableHeader, extra))?;
        if extra & flags != flags {
            return None;
        }
        let count = word(bytes, offset_of!(TableHeader, count))?;
        let index = size_of::<TableHeader>();
        let page_header = index + size_of::<PclnIndexHeader>();
        let pages = word(bytes, page_header + offset_of!(PclnPageHeader, page_count))?;
        let functions = word(bytes, index + offset_of!(PclnIndexHeader, function_count))?;
        let parents = word(bytes, index + offset_of!(PclnIndexHeader, parent_count))?;
        let mut chunk_specs: Vec<(&[u8], bool, Option<DeltaEncoding>)> = Vec::new();
        let mut pos = page_header + size_of::<PclnPageHeader>();
        for (len, indexed, encoding) in [
            ((pages as usize + 1) * size_of::<u32>(), false, None),
            (count as usize * size_of::<u32>(), false, Some(DeltaEncoding::Rows)),
            (functions as usize * size_of::<PclnFunction>(), true, Some(DeltaEncoding::Functions)),
            (parents as usize * size_of::<PclnParent>(), true, None),
        ] {
            for raw in bytes.get(pos..pos + len)?.chunks(PCLN_BLOCK_BYTES) {
                chunk_specs.push((raw, indexed, encoding));
            }
            pos += len;
        }
        let encoded_chunks: Vec<Option<(Vec<u8>, u32, u32)>> =
            crate::pipeline::par_map(&chunk_specs, |_, &(raw, indexed, encoding)| {
                let mut plain = Vec::new();
                let mut encoder = ZlibEncoder::new(&mut plain, level);
                encoder.write_all(raw).ok()?;
                encoder.finish().ok()?;
                let mut best = plain;
                let mut flag = 0u32;
                if let Some(encoding) = encoding.filter(|_| allow_delta) {
                    let mut delta = Vec::new();
                    encoding.encode(raw, &mut delta);
                    // The runtime bounds its temporary inflate buffer by the fixed-width block.
                    if delta.len() <= raw.len() {
                        let mut compressed_delta = Vec::new();
                        let mut encoder = ZlibEncoder::new(&mut compressed_delta, level);
                        encoder.write_all(&delta).ok()?;
                        encoder.finish().ok()?;
                        if compressed_delta.len() < best.len() {
                            best = compressed_delta;
                            flag = PCLN_DELTA_BLOCK;
                        }
                    }
                }
                let first_row = if indexed { word(raw, 0)? } else { 0 };
                Some((best, flag, first_row))
            });
        let mut blocks = Vec::with_capacity(encoded_chunks.len() * size_of::<PclnBlock>());
        let mut payload = Vec::new();
        let mut has_delta_blocks = false;
        for chunk in encoded_chunks {
            let (chunk_bytes, flag, first_row) = chunk?;
            let offset = u32::try_from(payload.len()).ok()?;
            payload.extend_from_slice(&chunk_bytes);
            if flag != 0 {
                has_delta_blocks = true;
            }
            PclnBlock {
                offset,
                len: (u32::try_from(payload.len()).ok()? - offset) | flag,
                first_row,
            }
            .write_to(&mut blocks);
        }
        let module_count = extra & !flags;
        let modules = bytes.get(pos..)?;
        if modules.len() != module_count as usize * size_of::<u32>() {
            return None;
        }
        // The paged encoder can omit consecutive identical lines when there
        // are no inline parents. Removing them also leaves these owner runs
        // unchanged. With parents, the encoder preserves the original rows.
        let owners = owner_runs(&p.pcln);
        let mut prefix = Vec::new();
        TableHeader {
            count,
            extra: PACKED_PCLN | module_count,
        }
        .write_to(&mut prefix);
        PackedPclnHeader {
            payload_offset: 0,
            payload_len: u32::try_from(payload.len()).ok()?,
            page_count: pages,
            function_count: functions,
            parent_count: parents,
            owner_count: u32::try_from(owners.len()).ok()?,
        }
        .write_to(&mut prefix);
        prefix.extend_from_slice(modules);
        for owner in owners {
            owner.write_to(&mut prefix);
        }
        prefix.extend_from_slice(&blocks);
        prefix.resize(prefix.len().next_multiple_of(8), 0);
        payload.resize(payload.len().next_multiple_of(8), 0);
        let saved = (end - start).checked_sub(prefix.len())?;
        if saved.checked_sub(payload.len() + 2 * PAYLOAD_GUARD)? < MIN_SAVING {
            return None;
        }
        // The displacement can only shrink if packed literals also shrink.
        u32::try_from(p.rodata.len() - saved + PAYLOAD_GUARD - start).ok()?;
        Some(Self {
            start,
            end,
            prefix,
            payload,
            has_delta_blocks,
        })
    }

    fn saved(&self) -> usize {
        self.end - self.start - self.prefix.len()
    }

    pub(crate) fn rodata_len(&self, len: usize) -> usize {
        len - self.saved() + self.payload.len() + 2 * PAYLOAD_GUARD
    }

    pub(crate) fn shift(&self, offset: usize) -> usize {
        if offset >= self.end {
            offset - self.saved()
        } else {
            offset
        }
    }

    pub(crate) fn symbol_size(&self, symbol: &DefinedSymbol) -> u32 {
        if symbol.name == SYM_PCLN_TABLE && symbol.section == SymSection::Rodata {
            self.prefix.len() as u32
        } else {
            symbol.size
        }
    }

    pub(crate) fn write_prefix(&self, source: &[u8], start: usize, out: &mut Vec<u8>) {
        out.extend_from_slice(&source[start..self.start]);
        out.extend_from_slice(&self.prefix);
        out.extend_from_slice(&source[self.end..]);
    }

    pub(crate) fn write_payload(&self, section_start: usize, table_start: usize, out: &mut Vec<u8>) {
        let payload = out.len() + PAYLOAD_GUARD;
        let offset = payload - section_start - table_start;
        let field = section_start
            + table_start
            + size_of::<TableHeader>()
            + offset_of!(PackedPclnHeader, payload_offset);
        out[field..field + size_of::<u32>()].copy_from_slice(&(offset as u32).to_le_bytes());
        out.resize(payload, 0);
        out.extend_from_slice(&self.payload);
        out.resize(out.len() + PAYLOAD_GUARD, 0);
    }

    pub(crate) fn start(&self) -> usize {
        self.start
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owner_runs_take_the_last_duplicate_and_outermost_inline_parent() {
        let row = |pc_offset, mod_atom, inline_parent| PclnEntry {
            pc_offset,
            mod_atom,
            fun_atom: 0,
            arity: 0,
            line: 1,
            inline_parent,
        };
        let lines = [
            row(4, 7, -1),
            row(8, 8, -1),
            row(12, 9, 0),
            row(16, 8, -1),
            row(16, 10, 2),
            row(20, 8, -1),
        ];
        let owners = owner_runs(&lines);
        let actual: Vec<_> = owners
            .iter()
            .map(|owner| (owner.pc, owner.mod_atom))
            .collect();
        assert_eq!(actual, [(4, 7), (8, 8), (12, 7), (20, 8)]);
    }
}
