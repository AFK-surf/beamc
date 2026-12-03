//! Allocation-free views of linked stack-map tables.

use core::slice;

use beamc_core::abi_names::tables::{
    COMPACT_STACK_MAPS, PACKED_STACK_MAPS, PACKED_STACK_MAP_BLOCK_ROWS,
    PACKED_STACK_MAP_WORD_PCS, PackedStackMapBlock, PackedStackMapHeader,
    STACK_MAP_DESCRIPTOR_BITS, STACK_MAP_DESCRIPTOR_MASK, STACK_MAP_PAGE_SHIFT,
    STACK_MAP_PC_MASK, StackMapDescriptor, StackMapIndexHeader, StackMapTableEntry, StackMapTableRoot,
    TableHeader,
};

pub(crate) enum StaticStackMaps {
    Flat {
        rows: &'static [StackMapTableEntry],
        roots: &'static [StackMapTableRoot],
    },
    Paged {
        pages: &'static [u32],
        rows: &'static [u32],
        descriptors: &'static [StackMapDescriptor],
        roots: &'static [StackMapTableRoot],
    },
    Packed {
        pages: &'static [u32],
        blocks: &'static [PackedStackMapBlock],
        stream: &'static [u8],
        descriptors: &'static [StackMapDescriptor],
        roots: &'static [StackMapTableRoot],
        pc_scale: u32,
    },
}

pub(crate) struct StaticStackMapFrame {
    pub pc_offset: u32,
    pub frame_size: u16,
    pub roots: &'static [StackMapTableRoot],
}

impl StaticStackMaps {
    /// # Safety
    /// `table` points to a complete, aligned stack map table emitted by beamc.
    /// The linked object and its table must stay loaded for the process lifetime.
    pub(crate) unsafe fn from_raw(table: *const TableHeader, packed: bool) -> Option<Self> {
        let header = &*table;
        let body = table.add(1);
        if packed {
            if header.extra & (COMPACT_STACK_MAPS | PACKED_STACK_MAPS) != PACKED_STACK_MAPS {
                return None;
            }
            let index = &*body.cast::<PackedStackMapHeader>();
            let block_count = index.block_count & !PACKED_STACK_MAP_WORD_PCS;
            if block_count == 0 || block_count > header.count {
                return None;
            }
            let pages = slice::from_raw_parts(
                body.cast::<PackedStackMapHeader>().add(1).cast::<u32>(),
                index.page_count as usize + 1,
            );
            let blocks = slice::from_raw_parts(
                pages.as_ptr().add(pages.len()).cast::<PackedStackMapBlock>(),
                block_count as usize,
            );
            let stream_start = blocks.as_ptr().add(blocks.len()).cast::<u8>();
            let stream_len = index.stream_bytes as usize;
            let stream = slice::from_raw_parts(stream_start, stream_len);
            let descriptors = slice::from_raw_parts(
                stream_start.add(stream_len.next_multiple_of(4)).cast::<StackMapDescriptor>(),
                index.descriptor_count as usize,
            );
            let roots = slice::from_raw_parts(
                descriptors.as_ptr().add(descriptors.len()).cast(),
                (header.extra & !PACKED_STACK_MAPS) as usize,
            );
            let pc_scale = if index.block_count & PACKED_STACK_MAP_WORD_PCS == 0 { 1 } else { 4 };
            return Some(Self::Packed { pages, blocks, stream, descriptors, roots, pc_scale });
        }

        let root_count = (header.extra & !COMPACT_STACK_MAPS) as usize;
        if header.extra & COMPACT_STACK_MAPS == 0 {
            let rows =
                slice::from_raw_parts(body.cast::<StackMapTableEntry>(), header.count as usize);
            let roots = slice::from_raw_parts(rows.as_ptr().add(rows.len()).cast(), root_count);
            return Some(Self::Flat { rows, roots });
        }

        let index = &*body.cast::<StackMapIndexHeader>();
        let pages = slice::from_raw_parts(
            body.cast::<StackMapIndexHeader>().add(1).cast::<u32>(),
            index.page_count as usize + 1,
        );
        let rows = slice::from_raw_parts(pages.as_ptr().add(pages.len()), header.count as usize);
        let descriptors = slice::from_raw_parts(
            rows.as_ptr().add(rows.len()).cast::<StackMapDescriptor>(),
            index.descriptor_count as usize,
        );
        let roots = slice::from_raw_parts(
            descriptors.as_ptr().add(descriptors.len()).cast(),
            root_count,
        );
        Some(Self::Paged {
            pages,
            rows,
            descriptors,
            roots,
        })
    }

    #[inline]
    pub(crate) fn index(&self, pc: u32) -> Option<usize> {
        match self {
            Self::Flat { rows, .. } => rows.binary_search_by_key(&pc, |row| row.pc_offset).ok(),
            Self::Paged { pages, rows, .. } => {
                let page = (pc >> STACK_MAP_PAGE_SHIFT) as usize;
                let bounds = pages.get(page..page + 2)?;
                let first = bounds[0] as usize;
                let entries = rows.get(first..bounds[1] as usize)?;
                let low = pc & STACK_MAP_PC_MASK;
                let relative = entries
                    .binary_search_by_key(&low, |row| row >> STACK_MAP_DESCRIPTOR_BITS)
                    .ok()?;
                Some(first + relative)
            }
            Self::Packed { pages, blocks, stream, pc_scale, .. } => {
                packed_index(pages, blocks, stream, *pc_scale, pc)
            }
        }
    }

    #[inline]
    pub(crate) fn frame(&self, index: usize, pc_offset: u32) -> Option<StaticStackMapFrame> {
        let (roots, first, count, frame_size) = match self {
            Self::Flat { rows, roots } => {
                let row = rows.get(index)?;
                (roots, row.first_root, row.root_count, row.frame_size)
            }
            Self::Paged {
                rows,
                descriptors,
                roots,
                ..
            } => {
                let id = rows.get(index)? & STACK_MAP_DESCRIPTOR_MASK;
                let desc = descriptors.get(id as usize)?;
                (roots, desc.first_root, desc.root_count, desc.frame_size)
            }
            Self::Packed { descriptors, roots, .. } => {
                let desc = descriptors.get(index)?;
                (roots, desc.first_root, desc.root_count, desc.frame_size)
            }
        };
        let roots = roots.get(first as usize..first as usize + count as usize)?;
        Some(StaticStackMapFrame {
            pc_offset,
            frame_size,
            roots,
        })
    }
}

// Only a cache miss needs to decode the packed stream. Keep it outside the
// inlined lookup so the flat and paged paths do not absorb the decoder.
#[cold]
#[inline(never)]
fn packed_index(
    pages: &[u32],
    blocks: &[PackedStackMapBlock],
    stream: &[u8],
    pc_scale: u32,
    pc: u32,
) -> Option<usize> {
    let page = (pc >> STACK_MAP_PAGE_SHIFT) as usize;
    let low = pc & STACK_MAP_PC_MASK;
    let bounds = pages.get(page..page + 2)?;
    let first = bounds[0] as usize;
    let page_blocks = blocks.get(first..bounds[1] as usize)?;
    let relative = page_blocks
        .partition_point(|block| u32::from(block.first_pc) <= low)
        .checked_sub(1)?;
    let block = &page_blocks[relative];
    let end = blocks.get(first + relative + 1)
        .map_or(stream.len(), |next| next.offset as usize);
    let mut bytes = stream.get(block.offset as usize..end)?;
    let mut position = u32::from(block.first_pc);
    let mut descriptor = None;
    for _ in 0..usize::from(block.rows).min(PACKED_STACK_MAP_BLOCK_ROWS) {
        let token = read_uleb128(&mut bytes)?;
        position = position.checked_add((token >> 1).checked_mul(pc_scale)?)?;
        if position > low {
            return None;
        }
        if token & 1 != 0 {
            descriptor = Some(read_uleb128(&mut bytes)? as usize);
        }
        if position == low {
            // The cache can use this index directly on subsequent
            // hits without decoding the block again.
            return descriptor;
        }
    }
    None
}

#[inline]
pub(crate) fn read_uleb128(bytes: &mut &[u8]) -> Option<u32> {
    let (first, tail) = bytes.split_first()?;
    *bytes = tail;
    if *first < 128 {
        return Some(u32::from(*first));
    }
    let mut value = u32::from(*first & 127);
    for shift in [7, 14, 21, 28] {
        let (next, tail) = bytes.split_first()?;
        *bytes = tail;
        if shift == 28 && *next > 15 {
            return None;
        }
        value |= u32::from(*next & 127) << shift;
        if *next < 128 {
            return Some(value);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_lookup_returns_a_descriptor_across_blocks_and_pages() {
        static PAGES: [u32; 4] = [0, 2, 2, 3];
        static BLOCKS: [PackedStackMapBlock; 3] = [
            PackedStackMapBlock { offset: 0, first_pc: 4, rows: 3 },
            PackedStackMapBlock { offset: 6, first_pc: 268, rows: 1 },
            PackedStackMapBlock { offset: 8, first_pc: 0, rows: 1 },
        ];
        static STREAM: [u8; 10] = [1, 1, 2, 129, 1, 0, 1, 1, 1, 0];
        static DESCRIPTORS: [StackMapDescriptor; 2] = [
            StackMapDescriptor { first_root: 0, frame_size: 8, root_count: 0 },
            StackMapDescriptor { first_root: 0, frame_size: 16, root_count: 1 },
        ];
        static ROOTS: [StackMapTableRoot; 1] = [
            StackMapTableRoot { loc_kind: 0, root_kind: 2, reg_or_slot: -16 },
        ];
        let maps = StaticStackMaps::Packed {
            pages: &PAGES, blocks: &BLOCKS, stream: &STREAM,
            descriptors: &DESCRIPTORS, roots: &ROOTS, pc_scale: 4,
        };
        for pc in [4, 8, 268] {
            let id = maps.index(pc).unwrap();
            assert_eq!(id, 1);
            let frame = maps.frame(id, pc).unwrap();
            assert_eq!((frame.pc_offset, frame.frame_size, frame.roots.len()), (pc, 16, 1));
        }
        assert_eq!(maps.index(264), Some(0));
        assert_eq!(maps.index(8192), Some(0));
        for pc in [0, 5, 269, 4096, 8196, u32::MAX] {
            assert_eq!(maps.index(pc), None);
        }
    }

    #[test]
    fn paged_lookup_preserves_frames_and_ordered_roots() {
        static ROOTS: [StackMapTableRoot; 2] = [
            StackMapTableRoot {
                loc_kind: 0,
                root_kind: 2,
                reg_or_slot: -16,
            },
            StackMapTableRoot {
                loc_kind: 1,
                root_kind: 1,
                reg_or_slot: 3,
            },
        ];
        static DESCRIPTORS: [StackMapDescriptor; 2] = [
            StackMapDescriptor {
                first_root: 0,
                frame_size: 40,
                root_count: 2,
            },
            StackMapDescriptor {
                first_root: 0,
                frame_size: 8,
                root_count: 0,
            },
        ];
        static PAGES: [u32; 4] = [0, 2, 2, 3];
        static ROWS: [u32; 3] = [0, (STACK_MAP_PC_MASK << STACK_MAP_DESCRIPTOR_BITS) | 1, 0];
        let maps = StaticStackMaps::Paged {
            pages: &PAGES,
            rows: &ROWS,
            descriptors: &DESCRIPTORS,
            roots: &ROOTS,
        };
        let last = 2 << STACK_MAP_PAGE_SHIFT;
        for pc in 0..=last + 1 {
            let frame = maps.index(pc).and_then(|idx| maps.frame(idx, pc));
            match pc {
                0 | 8192 => {
                    let frame = frame.expect("shared descriptor");
                    assert_eq!((frame.pc_offset, frame.frame_size), (pc, 40));
                    assert_eq!(
                        frame
                            .roots
                            .iter()
                            .map(|r| (r.loc_kind, r.root_kind, r.reg_or_slot))
                            .collect::<Vec<_>>(),
                        [(0, 2, -16), (1, 1, 3)]
                    );
                }
                STACK_MAP_PC_MASK => {
                    let frame = frame.expect("last byte of page");
                    assert_eq!((frame.pc_offset, frame.frame_size), (pc, 8));
                    assert!(frame.roots.is_empty());
                }
                _ => assert!(frame.is_none(), "non-safepoint {pc}"),
            }
        }
        assert!(maps.index(u32::MAX).is_none());
    }
}
