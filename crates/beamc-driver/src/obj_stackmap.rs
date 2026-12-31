//! Share contiguous root prefixes in the encoder's paged stack-map table.

use std::cmp::Reverse;
use std::mem::{offset_of, size_of};

use beamc_core::abi::{GcLocKind, GcRootKind, SYM_STACKMAP_TABLE};
use beamc_core::abi_names::tables::{
    CompactStackMapDescriptor, CompactStackMapHeader, PackedStackMapBlock, PackedStackMapHeader,
    ReflectionBlock, StackMapDescriptor, StackMapTableRoot, TableHeader, COMPACT_STACK_MAPS,
    COMPACT_STACK_MAP_BLOCK_ROWS, COMPACT_STACK_MAP_DEFLATED, COMPACT_STACK_MAP_V2_SCALED,
    PACKED_STACK_MAPS, PACKED_STACK_MAP_BLOCK_ROWS, PACKED_STACK_MAP_WORD_PCS,
    PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS, PROGRAM_DESC_MAGIC_PACKED_STARTUP,
    PROGRAM_DESC_MAGIC_PAGED_PCLN, SCALED_V2_BINARY_BASE, SCALED_V2_CSR_MASK_BASE,
    SCALED_V2_REG_BINARY_BASE, SCALED_V2_REG_TERM_BASE, STACK_MAP_DESCRIPTOR_BITS,
    STACK_MAP_DESCRIPTOR_MASK, STACK_MAP_SLOT_SCALE, STACK_MAP_STREAM_BLOCK_BYTES,
    STACK_MAP_WIDE_ROOT,
};
use beamc_core::encode::{CompiledProgram, DefinedSymbol, SymSection};

pub(crate) struct SharedStackRoots {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) bytes: Vec<u8>,
    table_size: u32,
    packed: bool,
    compact: bool,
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
        // The descriptor version, without its feature flags.
        let magic = u64::from_le_bytes(*program.relro.get(descriptor..)?.first_chunk()?)
            & !beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_MASK;
        if !matches!(magic, PROGRAM_DESC_MAGIC_PAGED_PCLN | PROGRAM_DESC_MAGIC_PACKED_STARTUP) {
            return shared;
        }
        let input = shared
            .as_ref()
            .map_or(input, |table| &table.bytes[..table.table_size as usize]);
        let Some((mut bytes, compact)) = pack_rows(input, true) else {
            return shared;
        };
        let padded = bytes.len().next_multiple_of(8);
        if padded >= input.len().next_multiple_of(8) {
            return shared;
        }
        let table_size = u32::try_from(bytes.len()).ok()?;
        bytes.resize(padded, 0);
        Some(Self {
            start,
            end,
            bytes,
            table_size,
            packed: true,
            compact,
        })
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
        let mut first_roots = vec![0; descriptor_count];
        let pooled = pool_prefixes(
            &root_ranges,
            &mut root_order,
            &mut first_roots,
            size_of::<StackMapTableRoot>(),
            0,
        )?;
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
            compact: false,
        })
    }

    pub(crate) fn is_compact(&self) -> bool {
        self.compact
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

fn pool_prefixes(
    ranges: &[&[u8]],
    order: &mut [usize],
    first_roots: &mut [u32],
    width: usize,
    flag: u32,
) -> Option<Vec<u8>> {
    order.sort_unstable_by_key(|&id| ranges[id]);
    let mut pool = Vec::new();
    let mut previous: &[u8] = &[];
    let mut first = 0;
    for &id in order.iter().rev() {
        let roots = ranges[id];
        if !previous.starts_with(roots) {
            first = u32::try_from(pool.len() / width).ok()?;
            pool.extend_from_slice(roots);
            previous = roots;
        }
        *first_roots.get_mut(id)? = if roots.is_empty() { 0 } else { first | flag };
    }
    Some(pool)
}

fn scaled_root_v2(root: &[u8; size_of::<StackMapTableRoot>()]) -> Option<u8> {
    let offset = offset_of!(StackMapTableRoot, reg_or_slot);
    let val = u16::try_from(i16::from_le_bytes([root[offset], root[offset + 1]])).ok()?;
    let loc_kind = root[offset_of!(StackMapTableRoot, loc_kind)];
    let root_kind = root[offset_of!(StackMapTableRoot, root_kind)];
    match loc_kind {
        k if k == GcLocKind::StackSlot as u8 => {
            if !val.is_multiple_of(STACK_MAP_SLOT_SCALE) {
                return None;
            }
            let index = u8::try_from(val / STACK_MAP_SLOT_SCALE).ok()?;
            match root_kind {
                rk if rk == GcRootKind::TaggedTerm as u8 && index < SCALED_V2_BINARY_BASE => {
                    Some(index)
                }
                rk if rk == GcRootKind::BinaryMatchBase as u8
                    && index < SCALED_V2_REG_TERM_BASE - SCALED_V2_BINARY_BASE =>
                {
                    Some(SCALED_V2_BINARY_BASE + index)
                }
                _ => None,
            }
        }
        k if k == GcLocKind::PhysReg as u8 && val < 8 => {
            let reg = val as u8;
            match root_kind {
                rk if rk == GcRootKind::TaggedTerm as u8 => Some(SCALED_V2_REG_TERM_BASE + reg),
                rk if rk == GcRootKind::BinaryMatchBase as u8 => {
                    Some(SCALED_V2_REG_BINARY_BASE + reg)
                }
                _ => None,
            }
        }
        k if k == GcLocKind::SavedCsrMask as u8
            && root_kind == GcRootKind::TaggedTerm as u8
            && (1..=127).contains(&val) =>
        {
            Some(SCALED_V2_CSR_MASK_BASE + (val as u8 - 1))
        }
        _ => None,
    }
}

struct CompactFrames {
    header: CompactStackMapHeader,
    wide_roots: u32,
    bytes: Vec<u8>,
}

fn compact_frames(
    descriptors: &[[u8; size_of::<StackMapDescriptor>()]],
    roots: &[u8],
    order: &[usize],
) -> Option<CompactFrames> {
    const ROOT_SIZE: usize = size_of::<StackMapTableRoot>();
    let mut ranges = Vec::with_capacity(descriptors.len());
    let mut frames = Vec::with_capacity(descriptors.len());
    for bytes in descriptors {
        let frame_size = u16::from_le_bytes([bytes[4], bytes[5]]);
        let root_count = u16::from_le_bytes([bytes[6], bytes[7]]);
        let first = word(bytes, 0)? as usize * ROOT_SIZE;
        ranges.push(roots.get(first..first.checked_add(root_count as usize * ROOT_SIZE)?)?);
        frames.push(StackMapDescriptor {
            first_root: 0,
            frame_size,
            root_count,
        });
    }
    let frame_scale = if frames.iter().all(|desc| desc.frame_size.is_multiple_of(16)) {
        16
    } else {
        8
    };

    let mut scaled = Vec::with_capacity(ranges.len());
    let mut short_ids = Vec::new();
    let mut wide_ids = Vec::new();
    for (id, range) in ranges.iter().enumerate() {
        let (roots, _) = range.as_chunks::<ROOT_SIZE>();
        let encoded = roots.iter().map(scaled_root_v2).collect::<Option<Vec<_>>>();
        if encoded.is_some() {
            short_ids.push(id);
        } else {
            wide_ids.push(id);
        }
        scaled.push(encoded);
    }
    let short_ranges: Vec<_> = scaled
        .iter()
        .map(|range| range.as_deref().unwrap_or_default())
        .collect();
    let mut first_roots = vec![0; descriptors.len()];
    let short_pool = pool_prefixes(&short_ranges, &mut short_ids, &mut first_roots, 1, 0)?;
    let wide_pool = pool_prefixes(
        &ranges,
        &mut wide_ids,
        &mut first_roots,
        ROOT_SIZE,
        STACK_MAP_WIDE_ROOT,
    )?;

    let mut overflow = Vec::new();
    let mut bytes = Vec::new();
    for &id in order {
        let desc = &mut frames[id];
        desc.first_root = first_roots[id];
        if let Some(compact) = CompactStackMapDescriptor::encode(desc, frame_scale) {
            compact.write_to(&mut bytes);
        } else {
            let index = u32::try_from(overflow.len()).ok()?;
            CompactStackMapDescriptor::escape(index)?.write_to(&mut bytes);
            overflow.push(StackMapDescriptor {
                first_root: desc.first_root,
                frame_size: desc.frame_size,
                root_count: desc.root_count,
            });
        }
    }

    let header = CompactStackMapHeader {
        overflow_descriptors: u32::try_from(overflow.len()).ok()?,
        scaled_roots: u32::try_from(short_pool.len()).ok()?,
        frame_scale: u32::from(frame_scale),
        reserved: COMPACT_STACK_MAP_V2_SCALED,
    };
    let wide_roots = u32::try_from(wide_pool.len() / ROOT_SIZE).ok()?;
    if wide_roots >= PACKED_STACK_MAPS {
        return None;
    }
    let old_size = size_of_val(descriptors) + roots.len();
    let new_size = size_of::<CompactStackMapHeader>()
        + bytes.len()
        + size_of_val(overflow.as_slice())
        + wide_pool.len()
        + short_pool.len();
    if old_size.checked_sub(new_size)? < 1024 {
        return None;
    }
    for desc in overflow {
        desc.write_to(&mut bytes);
    }
    bytes.extend_from_slice(&wide_pool);
    bytes.extend_from_slice(&short_pool);
    Some(CompactFrames {
        header,
        wide_roots,
        bytes,
    })
}

fn pack_rows(input: &[u8], allow_compact: bool) -> Option<(Vec<u8>, bool)> {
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

    let descriptors = input[desc_at..roots_at]
        .as_chunks::<{ size_of::<StackMapDescriptor>() }>()
        .0;
    let compact = if allow_compact {
        compact_frames(descriptors, &input[roots_at..], &order)
    } else {
        None
    };
    let max_rows = if compact.is_some() {
        COMPACT_STACK_MAP_BLOCK_ROWS
    } else {
        PACKED_STACK_MAP_BLOCK_ROWS
    };

    let mut directory = Vec::with_capacity(pages.len());
    let mut blocks = Vec::new();
    let mut stream = Vec::new();
    for page in pages.windows(2) {
        directory.push(u32::try_from(blocks.len()).ok()?);
        let mut previous_page_pc = None;
        for chunk in rows.get(page[0]..page[1])?.chunks(max_rows) {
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
    // For compact stack maps large enough to benefit, deflate `stream` in block-aligned ~16 KiB
    // chunks so GC only inflates chunks touched by live frames while `CompactFrames` stays
    // directly in file-backed `.rodata` (zero monolithic Anon allocation on first GC).
    let deflated_stream = compact.as_ref().and_then(|_| {
        if stream.len() < 8192 {
            return None;
        }
        let mut chunks: Vec<&[u8]> = Vec::new();
        let mut starts = Vec::new();
        let mut chunk_start = 0usize;
        for b in &blocks {
            let off = b.offset as usize;
            if off > chunk_start && off - chunk_start >= STACK_MAP_STREAM_BLOCK_BYTES {
                chunks.push(&stream[chunk_start..off]);
                starts.push(u32::try_from(chunk_start).ok()?);
                chunk_start = off;
            }
        }
        if chunk_start < stream.len() {
            chunks.push(&stream[chunk_start..]);
            starts.push(u32::try_from(chunk_start).ok()?);
        }
        let (recs, payload) = crate::obj_startup::pack_chunks_par(&chunks)?;
        let mut stream_blob =
            Vec::with_capacity(4 + starts.len() * 4 + recs.len() * size_of::<ReflectionBlock>() + payload.len());
        stream_blob.extend_from_slice(&u32::try_from(starts.len()).ok()?.to_le_bytes());
        for s in starts {
            stream_blob.extend_from_slice(&s.to_le_bytes());
        }
        for r in recs {
            r.write_to(&mut stream_blob);
        }
        stream_blob.extend_from_slice(&payload);
        (stream_blob.len().next_multiple_of(4) + 1024 < stream.len().next_multiple_of(4))
            .then_some(stream_blob)
    });

    let mut out = Vec::with_capacity(input.len());
    let wire_root_count = compact
        .as_ref()
        .map_or(root_count, |table| table.wide_roots);
    TableHeader {
        count,
        extra: PACKED_STACK_MAPS | wire_root_count,
    }
    .write_to(&mut out);
    let wire_stream_len = deflated_stream.as_ref().map_or(stream.len(), Vec::len);
    PackedStackMapHeader {
        page_count,
        block_count: block_count | if pc_scale == 4 { PACKED_STACK_MAP_WORD_PCS } else { 0 },
        stream_bytes: u32::try_from(wire_stream_len).ok()?,
        descriptor_count,
    }
    .write_to(&mut out);
    let compact_body = compact.map(|mut table| {
        if deflated_stream.is_some() {
            table.header.reserved |= COMPACT_STACK_MAP_DEFLATED;
        }
        table.header.write_to(&mut out);
        table.bytes
    });
    for page in directory {
        out.extend_from_slice(&page.to_le_bytes());
    }
    for block in blocks {
        block.write_to(&mut out);
    }
    if let Some(stream_blob) = deflated_stream {
        out.extend_from_slice(&stream_blob);
    } else {
        out.extend_from_slice(&stream);
    }
    out.resize(out.len().next_multiple_of(4), 0);
    if let Some(bytes) = compact_body {
        out.extend_from_slice(&bytes);
        return Some((out, true));
    }
    for id in order {
        out.extend_from_slice(&descriptors[id]);
    }
    out.extend_from_slice(&input[roots_at..]);
    Some((out, false))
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
    use beamc_core::abi_names::tables::{StackMapIndexHeader, STACK_MAP_PAGE_SHIFT};

    /// A feature flag in the descriptor's magic is not part of its version: a program
    /// with a bundle gets the same packed stack maps as one without.
    #[test]
    fn stack_maps_are_packed_whatever_feature_flags_the_descriptor_has() {
        use beamc_core::abi_names::tables::{PROGRAM_DESC_FLAG_BUNDLE, PROGRAM_DESC_FLAG_MASK};
        use beamc_core::abi_names::PROGRAM_DESC_FLAG_BIF_FAMILIES;

        let beam = include_bytes!("../tests/clbg_fixtures/otp29/lists.beam");
        let build = |bundle: &crate::Bundle| {
            let mut program =
                crate::compile_beams(&[beam.as_slice()], beamc_core::Target::LinuxX86_64, true)
                    .unwrap();
            let entry = crate::entry_xentry_symbol(&program, "lists", "append", 1).unwrap();
            crate::append_entry_glue_with_bundle(&mut program, &entry, 1, false, bundle).unwrap();
            let descriptor = metadata_descriptor(&program).unwrap();
            let magic = u64::from_le_bytes(*program.relro[descriptor..].first_chunk().unwrap());
            let packed = SharedStackRoots::encode(&program, descriptor).unwrap();
            (magic, packed.packed, packed.compact, packed.bytes)
        };
        let plain = build(&crate::Bundle::default());
        let bundled = build(&crate::Bundle {
            apps: vec!["stdlib".into()],
            ..crate::Bundle::default()
        });
        assert!(plain.1, "the fixture is large enough for its stack maps to be packed");
        assert_eq!(plain.0 & PROGRAM_DESC_FLAG_MASK, PROGRAM_DESC_FLAG_BIF_FAMILIES);
        assert_eq!(bundled.0, plain.0 | PROGRAM_DESC_FLAG_BUNDLE);
        assert_eq!((bundled.1, bundled.2, &bundled.3), (plain.1, plain.2, &plain.3));
    }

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
        let (packed, compact) = pack_rows(&bytes, false).unwrap();
        assert!(!compact);
        assert_eq!(word(&packed, 4), Some(PACKED_STACK_MAPS));
        assert_eq!(word(&packed, 12), Some(1 | PACKED_STACK_MAP_WORD_PCS));
        assert_eq!(word(&packed, 16), Some(5));
        assert_eq!(&packed[40..48], &[1, 0, 2, 3, 1, 0, 0, 0]);
        assert_eq!(&packed[48..56], &bytes[44..52]);
        assert_eq!(&packed[56..64], &bytes[36..44]);
    }

    #[test]
    fn pack_rows_deflated_stream_roundtrip() {
        // Build a large COMPACT_STACK_MAPS table: 18 pages x 500 rows = 9,000 rows
        // (each page is 4 KiB, step 8 bytes -> max pc_low = 3996 < 4096),
        // 300 descriptors x 4 scaled roots each -> triggers COMPACT_STACK_MAP_DEFLATED
        // across multiple 16 KiB stream chunks.
        let page_count = 18u32;
        let rows_per_page = 500u32;
        let total_rows = page_count * rows_per_page;
        let desc_count = 300u32;

        let mut bytes = Vec::new();
        let root_count = desc_count * 4;
        TableHeader {
            count: total_rows,
            extra: COMPACT_STACK_MAPS | root_count,
        }
        .write_to(&mut bytes);
        StackMapIndexHeader {
            page_count,
            descriptor_count: desc_count,
        }
        .write_to(&mut bytes);
        for p in 0..=page_count {
            bytes.extend_from_slice(&(p * rows_per_page).to_le_bytes());
        }

        let mut pcs = Vec::with_capacity(total_rows as usize);
        let mut raw_ids = Vec::with_capacity(total_rows as usize);
        let mut freqs = vec![0u32; desc_count as usize];
        for p in 0..page_count {
            for r in 0..rows_per_page {
                let pc_low = r * 8 + 4;
                let pc = (p << STACK_MAP_PAGE_SHIFT) | pc_low;
                // Deterministic pseudo-varied descriptor IDs so LEB128 stream > 16 KiB.
                let id = (p * 97 + r * 31 + (r / 7)) % desc_count;
                freqs[id as usize] += 1;
                pcs.push(pc);
                raw_ids.push(id as usize);
                let row = (pc_low << STACK_MAP_DESCRIPTOR_BITS) | id;
                bytes.extend_from_slice(&row.to_le_bytes());
            }
        }
        for d in 0..desc_count {
            StackMapDescriptor {
                first_root: d * 4,
                frame_size: 16 + ((d % 8) as u16) * 16,
                root_count: 4,
            }
            .write_to(&mut bytes);
        }
        for d in 0..desc_count {
            for k in 0..4u16 {
                StackMapTableRoot {
                    loc_kind: GcLocKind::StackSlot as u8,
                    root_kind: GcRootKind::TaggedTerm as u8,
                    reg_or_slot: (((d as u16 + k) % 32) * STACK_MAP_SLOT_SCALE) as i16,
                }
                .write_to(&mut bytes);
            }
        }

        let (packed, compact) = pack_rows(&bytes, true).expect("pack_rows");
        assert!(compact);
        // CompactStackMapHeader::reserved is at TableHeader(8) + PackedStackMapHeader(16) + 12 = 36.
        assert_eq!(
            word(&packed, 36),
            Some(COMPACT_STACK_MAP_DEFLATED | COMPACT_STACK_MAP_V2_SCALED),
            "expected COMPACT_STACK_MAP_DEFLATED | COMPACT_STACK_MAP_V2_SCALED flags"
        );
        // Verify V2 scaled encoder packs SavedCsrMask (1..=127) and PhysReg (0..=7) into 1 byte.
        let mut csr_buf = Vec::new();
        StackMapTableRoot {
            loc_kind: GcLocKind::SavedCsrMask as u8,
            root_kind: GcRootKind::TaggedTerm as u8,
            reg_or_slot: 127,
        }
        .write_to(&mut csr_buf);
        let csr_root: [u8; size_of::<StackMapTableRoot>()] = csr_buf.try_into().unwrap();
        assert_eq!(scaled_root_v2(&csr_root), Some(SCALED_V2_CSR_MASK_BASE + 126));
        let mut reg_buf = Vec::new();
        StackMapTableRoot {
            loc_kind: GcLocKind::PhysReg as u8,
            root_kind: GcRootKind::BinaryMatchBase as u8,
            reg_or_slot: 6,
        }
        .write_to(&mut reg_buf);
        let reg_root: [u8; size_of::<StackMapTableRoot>()] = reg_buf.try_into().unwrap();
        assert_eq!(scaled_root_v2(&reg_root), Some(SCALED_V2_REG_BINARY_BASE + 6));

        let mut order: Vec<usize> = (0..desc_count as usize).collect();
        order.sort_unstable_by_key(|&id| (Reverse(freqs[id]), id));
        let mut rank = vec![0usize; desc_count as usize];
        for (rk, &id) in order.iter().enumerate() {
            rank[id] = rk;
        }

        let mut aligned = vec![0u64; packed.len().div_ceil(8)];
        unsafe {
            std::ptr::copy_nonoverlapping(
                packed.as_ptr(),
                aligned.as_mut_ptr().cast::<u8>(),
                packed.len(),
            );
        }
        // Leak the small test fixture to satisfy `StaticStackMaps::from_raw`'s `'static` contract.
        let aligned: &'static [u64] = Box::leak(aligned.into_boxed_slice());
        let got = unsafe {
            beamrt::program::decode_stackmaps_for_test(
                aligned.as_ptr().cast::<TableHeader>(),
                &pcs,
            )
            .expect("decode_stackmaps_for_test")
        };
        for (i, &id) in raw_ids.iter().enumerate() {
            assert_eq!(
                got[i],
                Some(rank[id]),
                "stackmap index mismatch at row {i} pc={:#x}",
                pcs[i]
            );
        }
        // Unmapped PCs must return None.
        let missing = unsafe {
            beamrt::program::decode_stackmaps_for_test(
                aligned.as_ptr().cast::<TableHeader>(),
                &[0, 6, (1 << STACK_MAP_PAGE_SHIFT) + 2],
            )
            .expect("missing pc lookup")
        };
        assert_eq!(missing, vec![None, None, None]);
    }

    #[test]
    fn compact_stackmap_v2_roundtrips_scaled_and_wide_mixed_roots() {
        // Build a whole compact stackmap table with:
        // - desc 0: V2-scaled mixed roots (StackSlot Term, StackSlot Bin, PhysReg Term, PhysReg Bin, SavedCsrMask 127)
        // - desc 1: mixed roots forced into wide_pool (StackSlot Term 8 + SavedCsrMask 128 out of V2 1..=127 range)
        let desc0_roots = [
            (GcLocKind::StackSlot as u8, GcRootKind::TaggedTerm as u8, 24i16),
            (GcLocKind::StackSlot as u8, GcRootKind::BinaryMatchBase as u8, 40i16),
            (GcLocKind::PhysReg as u8, GcRootKind::TaggedTerm as u8, 3i16),
            (GcLocKind::PhysReg as u8, GcRootKind::BinaryMatchBase as u8, 6i16),
            (GcLocKind::SavedCsrMask as u8, GcRootKind::TaggedTerm as u8, 127i16),
        ];
        let desc1_roots = [
            (GcLocKind::StackSlot as u8, GcRootKind::TaggedTerm as u8, 8i16),
            (GcLocKind::PhysReg as u8, GcRootKind::TaggedTerm as u8, 2i16),
            (GcLocKind::SavedCsrMask as u8, GcRootKind::TaggedTerm as u8, 128i16),
        ];
        // Include 100 extra V2-scaled descriptors so `compact_frames` saves > 1024 B
        // and emits the compact V2 table.
        let extra_descs = 100u32;
        let desc_count = 2 + extra_descs;
        let total_roots = (desc0_roots.len() + desc1_roots.len()) as u32 + extra_descs * 4;
        let row_count = 300u32;

        let mut bytes = Vec::new();
        TableHeader {
            count: row_count,
            extra: COMPACT_STACK_MAPS | total_roots,
        }
        .write_to(&mut bytes);
        StackMapIndexHeader {
            page_count: 1,
            descriptor_count: desc_count,
        }
        .write_to(&mut bytes);
        bytes.extend_from_slice(&0u32.to_le_bytes());
        bytes.extend_from_slice(&row_count.to_le_bytes());

        let mut pcs = Vec::with_capacity(row_count as usize);
        for i in 0..row_count {
            // Keep pc < (1 << STACK_MAP_PAGE_SHIFT) == 4096 within page 0.
            let pc = 16 + i * 8;
            let desc_id = i % desc_count;
            pcs.push(pc);
            bytes.extend_from_slice(&((pc << STACK_MAP_DESCRIPTOR_BITS) | desc_id).to_le_bytes());
        }
        let mut next_root = 0u32;
        StackMapDescriptor {
            first_root: next_root,
            frame_size: 64,
            root_count: desc0_roots.len() as u16,
        }
        .write_to(&mut bytes);
        next_root += desc0_roots.len() as u32;
        StackMapDescriptor {
            first_root: next_root,
            frame_size: 96,
            root_count: desc1_roots.len() as u16,
        }
        .write_to(&mut bytes);
        next_root += desc1_roots.len() as u32;
        for d in 0..extra_descs {
            StackMapDescriptor {
                first_root: next_root,
                frame_size: 32 + ((d % 4) as u16) * 16,
                root_count: 4,
            }
            .write_to(&mut bytes);
            next_root += 4;
        }
        for &(loc_kind, root_kind, reg_or_slot) in desc0_roots.iter().chain(&desc1_roots) {
            StackMapTableRoot {
                loc_kind,
                root_kind,
                reg_or_slot,
            }
            .write_to(&mut bytes);
        }
        for d in 0..extra_descs {
            for k in 0..4u16 {
                StackMapTableRoot {
                    loc_kind: GcLocKind::StackSlot as u8,
                    root_kind: GcRootKind::TaggedTerm as u8,
                    reg_or_slot: (((d as u16 + k) % 32) * STACK_MAP_SLOT_SCALE) as i16,
                }
                .write_to(&mut bytes);
            }
        }

        let (packed, compact) = pack_rows(&bytes, true).expect("pack_rows");
        assert!(compact);
        let mut aligned = vec![0u64; packed.len().div_ceil(8)];
        unsafe {
            std::ptr::copy_nonoverlapping(
                packed.as_ptr(),
                aligned.as_mut_ptr().cast::<u8>(),
                packed.len(),
            );
        }
        // Leak the small test fixture to satisfy `StaticStackMaps::from_raw`'s `'static` contract.
        let aligned: &'static [u64] = Box::leak(aligned.into_boxed_slice());

        let (is_v2_0, fs0, got0) = unsafe {
            beamrt::program::decode_stackmap_roots_for_test(
                aligned.as_ptr().cast::<TableHeader>(),
                pcs[0],
            )
            .expect("decode desc0")
        };
        assert!(is_v2_0, "desc0 should use V2 1-byte scaled pool");
        assert_eq!(fs0, 64);
        assert_eq!(got0, desc0_roots);

        let (is_v2_1, fs1, got1) = unsafe {
            beamrt::program::decode_stackmap_roots_for_test(
                aligned.as_ptr().cast::<TableHeader>(),
                pcs[1],
            )
            .expect("decode desc1")
        };
        assert!(!is_v2_1, "desc1 with SavedCsrMask(128) must fall back to wide_pool");
        assert_eq!(fs1, 96);
        assert_eq!(got1, desc1_roots);
    }
}
