//! Share contiguous root prefixes in the encoder's paged stack-map table.

use beamc_core::abi::SYM_STACKMAP_TABLE;
use beamc_core::abi_names::tables::COMPACT_STACK_MAPS;
use beamc_core::encode::{CompiledProgram, DefinedSymbol, SymSection};

pub(crate) struct SharedStackRoots {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) bytes: Vec<u8>,
    table_size: u32,
}

fn word(bytes: &[u8], offset: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(offset..)?.first_chunk()?))
}

impl SharedStackRoots {
    pub(crate) fn encode(program: &CompiledProgram) -> Option<Self> {
        let symbol = program.symbols.iter().find(|symbol| {
            symbol.name == SYM_STACKMAP_TABLE && symbol.section == SymSection::Rodata
        })?;
        let start = symbol.offset as usize;
        let size = symbol.size as usize;
        let end = (start + size).next_multiple_of(8);
        let input = program.rodata.get(start..start + size)?;
        let flags = word(input, 4)?;
        if flags & COMPACT_STACK_MAPS == 0 {
            return None;
        }
        let count = word(input, 0)? as usize;
        let root_count = (flags & !COMPACT_STACK_MAPS) as usize;
        let page_count = word(input, 8)? as usize;
        let descriptor_count = word(input, 12)? as usize;
        if root_count < 256 || end > program.rodata.len() {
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
        })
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

/// Bare objects have no version record for external consumers of their tables.
pub(crate) fn metadata_descriptor(program: &CompiledProgram) -> Option<usize> {
    use beamc_core::abi_names::PROGRAM_DESC_SYMBOL;
    program
        .symbols
        .iter()
        .find(|entry| entry.name == PROGRAM_DESC_SYMBOL && entry.section == SymSection::Relro)
        .map(|entry| entry.offset as usize)
}
