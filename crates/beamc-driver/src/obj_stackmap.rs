//! Share contiguous root prefixes in the encoder's paged stack-map table.

use std::cmp::Reverse;
use std::mem::size_of;

use beamc_core::abi::SYM_STACKMAP_TABLE;
use beamc_core::abi_names::tables::{
    COMPACT_STACK_MAPS, PACKED_STACK_MAPS, PACKED_STACK_MAP_BLOCK_ROWS,
    PACKED_STACK_MAP_WORD_PCS, PackedStackMapBlock, PackedStackMapHeader,
    PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS, PROGRAM_DESC_MAGIC_PACKED_STARTUP,
    PROGRAM_DESC_MAGIC_PAGED_PCLN,
    STACK_MAP_DESCRIPTOR_BITS, STACK_MAP_DESCRIPTOR_MASK, StackMapDescriptor, TableHeader,
};
use beamc_core::encode::{CompiledProgram, DefinedSymbol, SymSection};

pub(crate) struct SharedStackRoots {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) bytes: Vec<u8>,
    table_size: u32,
    packed: bool,
}

fn word(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(offset..)?.first_chunk()?))
}

fn stack_map_symbol(program: &CompiledProgram) -> Option<&DefinedSymbol> {
    program.symbols.iter().find(|symbol| {
        symbol.name == SYM_STACKMAP_TABLE && symbol.section == SymSection::Rodata
    })
}

impl SharedStackRoots {
    pub(crate) fn encode(program: &CompiledProgram, descriptor: usize) -> Option<Self> {
        let symbol = stack_map_symbol(program)?;
        let start = symbol.offset as usize;
        let size = symbol.size as usize;
        let end = (start + size).next_multiple_of(8);
        let input = program.rodata.get(start..start + size)?;
        if end > program.rodata.len() {
            return None;
        }
        let shared = Self::share_prefixes(input, start, end);
        let magic = u64::from_le_bytes(*program.relro.get(descriptor..)?.first_chunk()?);
        if !matches!(magic, PROGRAM_DESC_MAGIC_PAGED_PCLN | PROGRAM_DESC_MAGIC_PACKED_STARTUP) {
            return shared;
        }
        let input = shared.as_ref().map_or(input, |table| &table.bytes[..table.table_size as usize]);
        let Some(mut bytes) = pack_rows(input) else {
            return shared;
        };
        let padded = bytes.len().next_multiple_of(8);
        if padded >= input.len().next_multiple_of(8) {
            return shared;
        }
        let table_size = u32::try_from(bytes.len()).ok()?;
        bytes.resize(padded, 0);
        Some(Self { start, end, bytes, table_size, packed: true })
    }

    fn share_prefixes(input: &[u8], start: usize, end: usize) -> Option<Self> {
        let flags = word(input, 4)?;
        if flags & COMPACT_STACK_MAPS == 0 {
            return None;
        }
        let count = word(input, 0)? as usize;
        let root_count = (flags & !COMPACT_STACK_MAPS) as usize;
        let page_count = word(input, 8)? as usize;
        let descriptor_count = word(input, 12)? as usize;
        if root_count < 256 {
            return None;
        }
        let row_bytes = 16 + (page_count + 1) * 4;
        let desc_bytes = row_bytes + count * 4;
        let roots = desc_bytes + descriptor_count * 8;
        if roots.checked_add(root_count * 4)? != input.len() {
            return None;
        }
        let root_ranges: Vec<_> = (0..descriptor_count)
            .map(|id| {
                let offset = desc_bytes + id * 8;
                let first = word(input, offset)? as usize * 4;
                let root_count =
                    u16::from_le_bytes(*input.get(offset + 6..)?.first_chunk()?) as usize;
                input.get(roots + first..roots + first + root_count * 4)
            })
            .collect::<Option<_>>()?;
        let mut root_order: Vec<_> = (0..descriptor_count).collect();
        root_order.sort_unstable_by_key(|&id| root_ranges[id]);
        let mut pooled = Vec::new();
        let mut first_roots = vec![0; descriptor_count];
        let mut previous: &[u8] = &[];
        let mut first_root = 0;
        for id in root_order.into_iter().rev() {
            let slice = root_ranges[id];
            if !previous.starts_with(slice) {
                first_root = u32::try_from(pooled.len() / 4).ok()?;
                pooled.extend_from_slice(slice);
                previous = slice;
            }
            first_roots[id] = if slice.is_empty() { 0 } else { first_root };
        }
        let table_size = u32::try_from(roots.checked_add(pooled.len())?).ok()?;
        let padded = (table_size as usize).next_multiple_of(8);
        if padded >= end - start {
            return None;
        }
        let mut bytes = Vec::with_capacity(padded);
        bytes.extend_from_slice(&input[..roots]);
        let pooled_count = u32::try_from(pooled.len() / 4).ok()?;
        bytes[4..8].copy_from_slice(&(COMPACT_STACK_MAPS | pooled_count).to_le_bytes());
        for (id, first_root) in first_roots.into_iter().enumerate() {
            let at = desc_bytes + id * 8;
            bytes[at..at + 4].copy_from_slice(&first_root.to_le_bytes());
        }
        bytes.extend_from_slice(&pooled);
        bytes.resize(padded, 0);
        Some(Self {
            start,
            end,
            bytes,
            table_size,
            packed: false,
        })
    }

    pub(crate) fn write_descriptor_version(&self, offset: usize, relro: &mut [u8]) {
        if self.packed {
            relro[offset..offset + 8].copy_from_slice(&PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS.to_le_bytes());
        }
    }

    pub(crate) fn saved(&self) -> usize {
        self.end - self.start - self.bytes.len()
    }

    pub(crate) fn shift(&self, offset: usize) -> usize {
        if offset >= self.end {
            offset - self.saved()
        } else {
            offset
        }
    }

    pub(crate) fn symbol_size(&self, symbol: &DefinedSymbol) -> u32 {
        if symbol.name == SYM_STACKMAP_TABLE && symbol.section == SymSection::Rodata {
            self.table_size
        } else {
            symbol.size
        }
    }
}

fn pack_rows(input: &[u8]) -> Option<Vec<u8>> {
    use crate::obj_startup::leb128;
    let count = word(input, 0)?;
    let flags = word(input, 4)?;
    let root_count = flags & !COMPACT_STACK_MAPS;
    if count == 0 || flags & COMPACT_STACK_MAPS == 0 || root_count >= PACKED_STACK_MAPS {
        return None;
    }
    let page_count = word(input, 8)?;
    let descriptor_count = word(input, 12)?;
    let entries_at = 16 + (page_count as usize + 1) * 4;
    let desc_at = entries_at + count as usize * 4;
    let roots_at = desc_at + descriptor_count as usize * size_of::<StackMapDescriptor>();
    if roots_at.checked_add(root_count as usize * 4)? != input.len() {
        return None;
    }
    let pages: Vec<_> = input.get(16..entries_at)?.as_chunks::<4>().0.iter()
        .map(|b| u32::from_le_bytes(*b) as usize).collect();
    if pages.first() != Some(&0) || pages.last() != Some(&(count as usize))
        || pages.windows(2).any(|p| p[0] > p[1])
    {
        return None;
    }
    let rows = input.get(entries_at..desc_at)?.as_chunks::<4>().0;
    let mut frequencies = vec![0u32; descriptor_count as usize];
    let mut pc_bits = 0;
    for row in rows {
        let row = u32::from_le_bytes(*row);
        let id = (row & STACK_MAP_DESCRIPTOR_MASK) as usize;
        *frequencies.get_mut(id)? += 1;
        pc_bits |= row >> STACK_MAP_DESCRIPTOR_BITS;
    }
    let pc_scale = if pc_bits & 3 == 0 { 4 } else { 1 };
    let mut order: Vec<_> = (0..descriptor_count as usize).collect();
    order.sort_unstable_by_key(|&id| (Reverse(frequencies[id]), id));
    let mut rank = vec![0; order.len()];
    for (key, &id) in order.iter().enumerate() {
        rank[id] = key as u32;
    }

    let mut directory = Vec::with_capacity(pages.len());
    let mut blocks = Vec::new();
    let mut stream = Vec::new();
    for page in pages.windows(2) {
        directory.push(u32::try_from(blocks.len()).ok()?);
        let mut previous_page_pc = None;
        for chunk in rows.get(page[0]..page[1])?.chunks(PACKED_STACK_MAP_BLOCK_ROWS) {
            let first_pc = u32::from_le_bytes(chunk[0]) >> STACK_MAP_DESCRIPTOR_BITS;
            blocks.push(PackedStackMapBlock {
                offset: u32::try_from(stream.len()).ok()?,
                first_pc: first_pc as u16,
                rows: chunk.len() as u16,
            });
            let mut previous_pc = first_pc;
            let mut previous_descriptor = None;
            for row in chunk {
                let row = u32::from_le_bytes(*row);
                let pc = row >> STACK_MAP_DESCRIPTOR_BITS;
                if previous_page_pc.is_some_and(|previous| pc <= previous) {
                    return None;
                }
                let delta = (pc - previous_pc) / pc_scale;
                let id = rank[(row & STACK_MAP_DESCRIPTOR_MASK) as usize];
                let changed = previous_descriptor != Some(id);
                leb128((delta << 1) | u32::from(changed), &mut stream);
                if changed {
                    leb128(id, &mut stream);
                    previous_descriptor = Some(id);
                }
                previous_pc = pc;
                previous_page_pc = Some(pc);
            }
        }
    }
    let block_count = u32::try_from(blocks.len()).ok()?;
    if block_count >= PACKED_STACK_MAP_WORD_PCS {
        return None;
    }
    directory.push(block_count);
    let mut out = Vec::with_capacity(input.len());
    TableHeader { count, extra: PACKED_STACK_MAPS | root_count }.write_to(&mut out);
    PackedStackMapHeader {
        page_count,
        block_count: block_count | if pc_scale == 4 { PACKED_STACK_MAP_WORD_PCS } else { 0 },
        stream_bytes: u32::try_from(stream.len()).ok()?,
        descriptor_count,
    }.write_to(&mut out);
    for page in directory {
        out.extend_from_slice(&page.to_le_bytes());
    }
    for block in blocks {
        block.write_to(&mut out);
    }
    out.extend_from_slice(&stream);
    out.resize(out.len().next_multiple_of(4), 0);
    let descriptors = input[desc_at..roots_at].as_chunks::<{size_of::<StackMapDescriptor>()}>().0;
    for id in order {
        out.extend_from_slice(&descriptors[id]);
    }
    out.extend_from_slice(&input[roots_at..]);
    Some(out)
}

/// Bare objects have no version record for external consumers of their tables.
pub(crate) fn metadata_descriptor(program: &CompiledProgram) -> Option<usize> {
    use beamc_core::abi_names::PROGRAM_DESC_SYMBOL;
    program
        .symbols
        .iter()
        .find(|entry| entry.name == PROGRAM_DESC_SYMBOL && entry.section == SymSection::Relro)
        .map(|entry| entry.offset as usize)
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::abi_names::tables::StackMapIndexHeader;

    #[test]
    fn packing_reorders_descriptors_and_omits_repeated_ids() {
        let mut bytes = Vec::new();
        TableHeader { count: 3, extra: COMPACT_STACK_MAPS }.write_to(&mut bytes);
        StackMapIndexHeader { page_count: 1, descriptor_count: 2 }.write_to(&mut bytes);
        for word in [0u32, 3, 1, (4 << STACK_MAP_DESCRIPTOR_BITS) | 1, 8 << STACK_MAP_DESCRIPTOR_BITS] {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        for frame_size in [8, 16] {
            StackMapDescriptor { first_root: 0, frame_size, root_count: 0 }.write_to(&mut bytes);
        }
        let packed = pack_rows(&bytes).unwrap();
        assert_eq!(word(&packed, 4), Some(PACKED_STACK_MAPS));
        assert_eq!(word(&packed, 12), Some(1 | PACKED_STACK_MAP_WORD_PCS));
        assert_eq!(word(&packed, 16), Some(5));
        assert_eq!(&packed[40..48], &[1, 0, 2, 3, 1, 0, 0, 0]);
        assert_eq!(&packed[48..56], &bytes[44..52]);
        assert_eq!(&packed[56..64], &bytes[36..44]);
    }
}
