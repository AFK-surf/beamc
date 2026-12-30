//! Allocation-free views of linked stack-map tables.

use core::slice;

use beamc_core::abi_names::tables::{
    CompactStackMapDescriptor, CompactStackMapHeader, PackedStackMapBlock, PackedStackMapHeader,
    ReflectionBlock, StackMapDescriptor, StackMapIndexHeader, StackMapTableEntry,
    StackMapTableRoot, TableHeader, COMPACT_STACK_MAPS, COMPACT_STACK_MAP_BLOCK_ROWS,
    COMPACT_STACK_MAP_DEFLATED, COMPACT_STACK_MAP_V2_SCALED, PACKED_STACK_MAPS,
    PACKED_STACK_MAP_BLOCK_ROWS, PACKED_STACK_MAP_WORD_PCS, STACK_MAP_DESCRIPTOR_BITS,
    STACK_MAP_DESCRIPTOR_MASK, STACK_MAP_PAGE_SHIFT, STACK_MAP_PC_MASK, STACK_MAP_WIDE_ROOT,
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
    Compact {
        pages: &'static [u32],
        blocks: &'static [PackedStackMapBlock],
        stream: &'static [u8],
        frames: CompactFrames,
        pc_scale: u32,
    },
    CompactLazy {
        pages: &'static [u32],
        blocks: &'static [PackedStackMapBlock],
        stream_starts: &'static [u32],
        stream_blocks: &'static crate::lazy_blocks::LazyBlocks,
        frames: CompactFrames,
        pc_scale: u32,
    },
}

pub(crate) struct CompactFrames {
    bytes: &'static [u8],
    overflow_start: u32,
    wide_start: u32,
    scaled_start: u32,
    frame_scale: u16,
    v2_scaled: bool,
}

impl CompactFrames {
    #[inline]
    fn frame(&self, index: usize, pc_offset: u32) -> Option<StaticStackMapFrame> {
        let bytes = self.bytes;
        let overflow_start = self.overflow_start as usize;
        let wide_start = self.wide_start as usize;
        let scaled_start = self.scaled_start as usize;
        // The loader checked the contiguous buffer and its four-byte alignment.
        // All of these records consist exclusively of integer wire fields.
        let descriptors = unsafe {
            slice::from_raw_parts(
                bytes.as_ptr().cast::<CompactStackMapDescriptor>(),
                overflow_start / size_of::<CompactStackMapDescriptor>(),
            )
        };
        let packed = descriptors.get(index)?;
        let desc = if let Some(i) = packed.overflow_index() {
            let overflow = unsafe {
                slice::from_raw_parts(
                    bytes
                        .as_ptr()
                        .add(overflow_start)
                        .cast::<StackMapDescriptor>(),
                    (wide_start - overflow_start) / size_of::<StackMapDescriptor>(),
                )
            };
            let old = overflow.get(i)?;
            StackMapDescriptor {
                first_root: old.first_root,
                frame_size: old.frame_size,
                root_count: old.root_count,
            }
        } else {
            packed.decode(self.frame_scale)
        };
        let start = (desc.first_root & !STACK_MAP_WIDE_ROOT) as usize;
        let range = start..start + desc.root_count as usize;
        let roots = if desc.first_root & STACK_MAP_WIDE_ROOT != 0 {
            let wide_roots = unsafe {
                slice::from_raw_parts(
                    bytes.as_ptr().add(wide_start).cast::<StackMapTableRoot>(),
                    (scaled_start - wide_start) / size_of::<StackMapTableRoot>(),
                )
            };
            StaticRoots::Wide(wide_roots.get(range)?)
        } else if self.v2_scaled {
            StaticRoots::ScaledV2(bytes[scaled_start..].get(range)?)
        } else {
            StaticRoots::Scaled(bytes[scaled_start..].get(range)?)
        };
        Some(StaticStackMapFrame {
            pc_offset,
            frame_size: desc.frame_size,
            roots,
        })
    }
}

pub(crate) enum StaticRoots {
    Wide(&'static [StackMapTableRoot]),
    Scaled(&'static [u8]),
    ScaledV2(&'static [u8]),
}

pub(crate) struct StaticStackMapFrame {
    pub pc_offset: u32,
    pub frame_size: u16,
    pub roots: StaticRoots,
}

impl StaticStackMaps {
    /// # Safety
    /// `table` points to a complete, aligned stack map table emitted by beamc.
    /// The linked object and its table must stay loaded for the process lifetime.
    pub(crate) unsafe fn from_raw(
        table: *const TableHeader,
        packed: bool,
        compact: bool,
    ) -> Option<Self> {
        let header = &*table;
        let body = table.add(1);
        if packed || compact {
            if header.extra & (COMPACT_STACK_MAPS | PACKED_STACK_MAPS) != PACKED_STACK_MAPS {
                return None;
            }
            let index = &*body.cast::<PackedStackMapHeader>();
            let block_count = index.block_count & !PACKED_STACK_MAP_WORD_PCS;
            if block_count == 0 || block_count > header.count {
                return None;
            }
            let after_index = body.cast::<PackedStackMapHeader>().add(1);
            let compact_header = compact.then(|| &*after_index.cast::<CompactStackMapHeader>());
            let page_start = if compact {
                after_index.cast::<CompactStackMapHeader>().add(1).cast()
            } else {
                after_index.cast::<u32>()
            };
            let pages = slice::from_raw_parts(page_start, index.page_count as usize + 1);
            let blocks = slice::from_raw_parts(
                pages.as_ptr().add(pages.len()).cast::<PackedStackMapBlock>(),
                block_count as usize,
            );
            let stream_start = blocks.as_ptr().add(blocks.len()).cast::<u8>();
            let stream_len = index.stream_bytes as usize;
            let stream = slice::from_raw_parts(stream_start, stream_len);
            let descriptor_start = stream_start.add(stream_len.next_multiple_of(4));
            let descriptor_count = index.descriptor_count as usize;
            let wide_count = (header.extra & !PACKED_STACK_MAPS) as usize;
            let pc_scale = if index.block_count & PACKED_STACK_MAP_WORD_PCS == 0 {
                1
            } else {
                4
            };

            if let Some(header) = compact_header {
                let allowed_flags = COMPACT_STACK_MAP_DEFLATED | COMPACT_STACK_MAP_V2_SCALED;
                let deflated = header.reserved & COMPACT_STACK_MAP_DEFLATED != 0;
                let v2_scaled = header.reserved & COMPACT_STACK_MAP_V2_SCALED != 0;
                if !matches!(header.frame_scale, 8 | 16)
                    || (header.reserved & !allowed_flags) != 0
                    || header.overflow_descriptors as usize > descriptor_count
                {
                    return None;
                }
                let overflow_start = descriptor_count * size_of::<CompactStackMapDescriptor>();
                let wide_start = overflow_start
                    + header.overflow_descriptors as usize * size_of::<StackMapDescriptor>();
                let scaled_start = wide_start + wide_count * size_of::<StackMapTableRoot>();
                let len = scaled_start + header.scaled_roots as usize;
                let frames = CompactFrames {
                    overflow_start: overflow_start.try_into().ok()?,
                    wide_start: wide_start.try_into().ok()?,
                    scaled_start: scaled_start.try_into().ok()?,
                    frame_scale: header.frame_scale as u16,
                    v2_scaled,
                    bytes: slice::from_raw_parts(descriptor_start, len),
                };
                if deflated {
                    if !(stream.as_ptr() as usize).is_multiple_of(core::mem::align_of::<u32>()) {
                        return None;
                    }
                    let chunk_count = u32::from_le_bytes(*stream.first_chunk()?) as usize;
                    let starts_len = chunk_count.checked_mul(4)?;
                    let recs_len = chunk_count.checked_mul(size_of::<ReflectionBlock>())?;
                    let meta_end = 4usize.checked_add(starts_len)?.checked_add(recs_len)?;
                    if meta_end > stream.len() {
                        return None;
                    }
                    let starts = slice::from_raw_parts(stream.as_ptr().add(4).cast::<u32>(), chunk_count);
                    let recs = slice::from_raw_parts(
                        stream.as_ptr().add(4 + starts_len).cast::<ReflectionBlock>(),
                        chunk_count,
                    );
                    let payload = &stream[meta_end..];
                    let stream_blocks = crate::lazy_blocks::LazyBlocks::from_parts(recs, payload)?;
                    return Some(Self::CompactLazy {
                        pages,
                        blocks,
                        stream_starts: starts,
                        stream_blocks: Box::leak(Box::new(stream_blocks)),
                        frames,
                        pc_scale,
                    });
                }
                return Some(Self::Compact {
                    pages,
                    blocks,
                    stream,
                    frames,
                    pc_scale,
                });
            }

            let descriptors = slice::from_raw_parts(
                descriptor_start.cast::<StackMapDescriptor>(),
                descriptor_count,
            );
            let roots = slice::from_raw_parts(
                descriptors.as_ptr().add(descriptors.len()).cast(),
                wide_count,
            );
            return Some(Self::Packed {
                pages,
                blocks,
                stream,
                descriptors,
                roots,
                pc_scale,
            });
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
            Self::Packed {
                pages,
                blocks,
                stream,
                pc_scale,
                ..
            } => packed_index(
                pages,
                blocks,
                stream,
                *pc_scale,
                pc,
                PACKED_STACK_MAP_BLOCK_ROWS,
            ),
            Self::Compact {
                pages,
                blocks,
                stream,
                pc_scale,
                ..
            } => packed_index(
                pages,
                blocks,
                stream,
                *pc_scale,
                pc,
                COMPACT_STACK_MAP_BLOCK_ROWS,
            ),
            Self::CompactLazy {
                pages,
                blocks,
                stream_starts,
                stream_blocks,
                pc_scale,
                ..
            } => packed_index_lazy(
                pages,
                blocks,
                stream_starts,
                stream_blocks,
                *pc_scale,
                pc,
                COMPACT_STACK_MAP_BLOCK_ROWS,
            ),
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
            Self::Compact { frames, .. } => return frames.frame(index, pc_offset),
            Self::CompactLazy { frames, .. } => return frames.frame(index, pc_offset),
        };
        let roots = roots.get(first as usize..first as usize + count as usize)?;
        Some(StaticStackMapFrame {
            pc_offset,
            frame_size,
            roots: StaticRoots::Wide(roots),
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
    max_rows: usize,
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
    for _ in 0..usize::from(block.rows).min(max_rows) {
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

#[inline(never)]
fn packed_index_lazy(
    pages: &[u32],
    blocks: &[PackedStackMapBlock],
    stream_starts: &[u32],
    stream_blocks: &crate::lazy_blocks::LazyBlocks,
    pc_scale: u32,
    pc: u32,
    max_rows: usize,
) -> Option<usize> {
    let page = (pc >> STACK_MAP_PAGE_SHIFT) as usize;
    let low = pc & STACK_MAP_PC_MASK;
    let bounds = pages.get(page..page + 2)?;
    let first = bounds[0] as usize;
    let page_blocks = blocks.get(first..bounds[1] as usize)?;
    let relative = page_blocks
        .partition_point(|block| u32::from(block.first_pc) <= low)
        .checked_sub(1)?;
    let block_idx = first + relative;
    let block = &page_blocks[relative];
    let chunk_idx = stream_starts
        .partition_point(|&s| s <= block.offset)
        .checked_sub(1)?;
    let chunk_start = stream_starts[chunk_idx] as usize;
    let chunk = stream_blocks.block(chunk_idx)?;
    let start_in_chunk = (block.offset as usize).checked_sub(chunk_start)?;
    let end_in_chunk = blocks.get(block_idx + 1).map_or(chunk.len(), |next| {
        (next.offset as usize)
            .saturating_sub(chunk_start)
            .min(chunk.len())
    });
    let mut bytes = chunk.get(start_in_chunk..end_in_chunk)?;
    let mut position = u32::from(block.first_pc);
    let mut descriptor = None;
    for _ in 0..usize::from(block.rows).min(max_rows) {
        let token = read_uleb128(&mut bytes)?;
        position = position.checked_add((token >> 1).checked_mul(pc_scale)?)?;
        if position > low {
            return None;
        }
        if token & 1 != 0 {
            descriptor = Some(read_uleb128(&mut bytes)? as usize);
        }
        if position == low {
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
    fn compact_table_locates_late_rows_and_preserves_full_descriptors() {
        let mut stream = vec![1, 0];
        stream.extend(std::iter::repeat_n(2, 64));
        stream.extend_from_slice(&[3, 1]);
        let mut wire = Vec::new();
        TableHeader {
            count: 66,
            extra: PACKED_STACK_MAPS | 1,
        }
        .write_to(&mut wire);
        PackedStackMapHeader {
            page_count: 1,
            block_count: 1 | PACKED_STACK_MAP_WORD_PCS,
            stream_bytes: stream.len() as u32,
            descriptor_count: 2,
        }
        .write_to(&mut wire);
        CompactStackMapHeader {
            overflow_descriptors: 1,
            scaled_roots: 3,
            frame_scale: 16,
            reserved: 0,
        }
        .write_to(&mut wire);
        wire.extend_from_slice(&0u32.to_le_bytes());
        wire.extend_from_slice(&1u32.to_le_bytes());
        PackedStackMapBlock {
            offset: 0,
            first_pc: 0,
            rows: 66,
        }
        .write_to(&mut wire);
        wire.extend_from_slice(&stream);
        wire.resize(wire.len().next_multiple_of(4), 0);

        let short = StackMapDescriptor {
            first_root: 0,
            frame_size: 64,
            root_count: 3,
        };
        CompactStackMapDescriptor::encode(&short, 16)
            .unwrap()
            .write_to(&mut wire);
        CompactStackMapDescriptor::escape(0)
            .unwrap()
            .write_to(&mut wire);
        StackMapDescriptor {
            first_root: STACK_MAP_WIDE_ROOT,
            frame_size: 4096,
            root_count: 1,
        }
        .write_to(&mut wire);
        StackMapTableRoot {
            loc_kind: 0,
            root_kind: 1,
            reg_or_slot: 9,
        }
        .write_to(&mut wire);
        wire.extend_from_slice(&[23, 193, 3]);
        wire.resize(wire.len().next_multiple_of(4), 0);
        let words: Vec<_> = wire
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word| u32::from_le_bytes(*word))
            .collect();
        let words = Box::leak(words.into_boxed_slice());
        let table = words.as_ptr().cast::<TableHeader>();
        let maps = unsafe { StaticStackMaps::from_raw(table, true, true) }.unwrap();
        let frame = maps.frame(maps.index(256).unwrap(), 256).unwrap();
        assert_eq!(frame.frame_size, 64);
        assert!(matches!(frame.roots, StaticRoots::Scaled([23, 193, 3])));
        let frame = maps.frame(maps.index(260).unwrap(), 260).unwrap();
        assert_eq!(frame.frame_size, 4096);
        let StaticRoots::Wide([root]) = frame.roots else {
            panic!("legacy root")
        };
        assert_eq!((root.loc_kind, root.root_kind, root.reg_or_slot), (0, 1, 9));
        assert!(maps.index(257).is_none());
        assert!(maps.index(264).is_none());
    }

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
            let StaticRoots::Wide(roots) = frame.roots else {
                panic!("legacy roots")
            };
            assert_eq!(
                (frame.pc_offset, frame.frame_size, roots.len()),
                (pc, 16, 1)
            );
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
                    let StaticRoots::Wide(roots) = frame.roots else {
                        panic!("paged roots")
                    };
                    assert_eq!(
                        roots
                            .iter()
                            .map(|r| (r.loc_kind, r.root_kind, r.reg_or_slot))
                            .collect::<Vec<_>>(),
                        [(0, 2, -16), (1, 1, 3)]
                    );
                }
                STACK_MAP_PC_MASK => {
                    let frame = frame.expect("last byte of page");
                    assert_eq!((frame.pc_offset, frame.frame_size), (pc, 8));
                    assert!(matches!(frame.roots, StaticRoots::Wide([])));
                }
                _ => assert!(frame.is_none(), "non-safepoint {pc}"),
            }
        }
        assert!(maps.index(u32::MAX).is_none());
    }
}
