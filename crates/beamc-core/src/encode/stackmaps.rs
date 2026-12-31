//! Paged exact-PC indices for stack maps in the linked program.

use alloc::vec::Vec;
use core::mem::size_of;

use crate::CompileError;
use crate::abi::StackMapEntry;
use crate::abi_names::tables::{
    COMPACT_STACK_MAPS, STACK_MAP_DESCRIPTOR_BITS, STACK_MAP_DESCRIPTOR_MASK, STACK_MAP_PAGE_SHIFT,
    STACK_MAP_PC_MASK, StackMapDescriptor, StackMapIndexHeader, StackMapTableEntry,
    StackMapTableRoot, TableHeader,
};

use super::enc_err;

/// Uses the existing interned root slices. The legacy writer handles very large
/// descriptor palettes and tables too sparse to benefit from a page directory.
pub(super) fn write_compact(
    entries: &[StackMapEntry],
    first_roots: &[u32],
    roots: &[u8],
    out: &mut Vec<u8>,
) -> Result<bool, CompileError> {
    let Some(last) = entries.last() else {
        return Ok(false);
    };
    let page_count = (last.pc_offset >> STACK_MAP_PAGE_SHIFT) + 1;
    let directory_bytes = (page_count as usize + 1) * size_of::<u32>();
    let map_bytes = entries.len() * size_of::<u32>();
    let old_row_bytes = entries.len() * size_of::<StackMapTableEntry>();
    let index_bytes = size_of::<StackMapIndexHeader>() + directory_bytes + map_bytes;
    if index_bytes >= old_row_bytes {
        return Ok(false);
    }

    let mut order = Vec::with_capacity(entries.len());
    for (i, entry) in entries.iter().enumerate() {
        let count = u16::try_from(entry.roots.len())
            .map_err(|_| enc_err("too many roots at one safepoint"))?;
        let descriptor = (first_roots[i], entry.frame_size, count);
        order.push((descriptor, i));
    }
    order.sort_unstable_by_key(|&(key, _)| key);
    let mut ids = Vec::new();
    ids.resize(entries.len(), 0u32);
    let mut descriptors = Vec::new();
    let mut previous = None;
    for (descriptor, index) in order {
        if previous != Some(descriptor) {
            if descriptors.len() > STACK_MAP_DESCRIPTOR_MASK as usize {
                return Ok(false);
            }
            let (first_root, frame_size, root_count) = descriptor;
            descriptors.push(StackMapDescriptor {
                first_root,
                frame_size,
                root_count,
            });
            previous = Some(descriptor);
        }
        ids[index] = (descriptors.len() - 1) as u32;
    }
    if index_bytes + descriptors.len() * size_of::<StackMapDescriptor>() >= old_row_bytes {
        return Ok(false);
    }

    let root_count = (roots.len() / size_of::<StackMapTableRoot>()) as u32;
    TableHeader {
        count: entries.len() as u32,
        extra: root_count | COMPACT_STACK_MAPS,
    }
    .write_to(out);
    StackMapIndexHeader {
        page_count,
        descriptor_count: descriptors.len() as u32,
    }
    .write_to(out);

    let mut row = 0;
    for page in 0..page_count {
        out.extend_from_slice(&(row as u32).to_le_bytes());
        while row < entries.len() && entries[row].pc_offset >> STACK_MAP_PAGE_SHIFT == page {
            row += 1;
        }
    }
    out.extend_from_slice(&(row as u32).to_le_bytes());
    for (entry, id) in entries.iter().zip(ids) {
        let row = ((entry.pc_offset & STACK_MAP_PC_MASK) << STACK_MAP_DESCRIPTOR_BITS) | id;
        out.extend_from_slice(&row.to_le_bytes());
    }
    for descriptor in descriptors {
        descriptor.write_to(out);
    }
    out.extend_from_slice(roots);
    Ok(true)
}
