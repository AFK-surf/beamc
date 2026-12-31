//! On-demand block-deflated `.rodata` reader backed by per-block `OnceLock` caches.
//!
//! Only blocks actually touched at runtime are inflated into anonymous memory; untouched
//! blocks stay zero-Anon in file-backed `.rodata`.

use beamc_core::abi_names::tables::{ReflectionBlock, REFLECTION_RAW_BLOCK};
use core::mem::{align_of, size_of};
use std::sync::OnceLock;

/// Inflate a single zlib stream of exact known uncompressed length `expected_len`.
#[cold]
pub(crate) fn inflate_zlib(input: &[u8], expected_len: usize) -> Option<Vec<u8>> {
    if expected_len == 0 {
        return Some(Vec::new());
    }
    let mut output = vec![0u8; expected_len + 1];
    let mut inflater = zlib_rs::Inflate::new(true, 15);
    let status = inflater
        .decompress(input, &mut output, zlib_rs::InflateFlush::Finish)
        .ok()?;
    if status != zlib_rs::Status::StreamEnd
        || inflater.total_in() as usize != input.len()
        || inflater.total_out() as usize != expected_len
    {
        return None;
    }
    output.truncate(expected_len);
    Some(output)
}

#[derive(Debug)]
pub(crate) struct LazyBlocks {
    blocks: &'static [ReflectionBlock],
    payload: &'static [u8],
    cache: Box<[OnceLock<Box<[u8]>>]>,
}

impl LazyBlocks {
    /// Validate and construct a lazy block reader from pre-sliced `blocks` and `payload`.
    pub(crate) fn from_parts(
        blocks: &'static [ReflectionBlock],
        payload: &'static [u8],
    ) -> Option<Self> {
        for b in blocks {
            let off = b.offset as usize;
            let len = (b.len & !REFLECTION_RAW_BLOCK) as usize;
            let end = off.checked_add(len)?;
            if end > payload.len() {
                return None;
            }
            if b.len & REFLECTION_RAW_BLOCK != 0 && len != b.raw_len as usize {
                return None;
            }
        }
        let mut cache = Vec::with_capacity(blocks.len());
        cache.resize_with(blocks.len(), OnceLock::new);
        Some(Self {
            blocks,
            payload,
            cache: cache.into_boxed_slice(),
        })
    }

    /// Parse `[u32 block_count][ReflectionBlock; block_count][payload...]` from 4-byte-aligned
    /// static `.rodata`.
    pub(crate) fn from_prefixed(bytes: &'static [u8]) -> Option<Self> {
        let count = u32::from_le_bytes(*bytes.first_chunk()?) as usize;
        let dir_len = count.checked_mul(size_of::<ReflectionBlock>())?;
        let (dir, payload) = bytes.get(4..)?.split_at_checked(dir_len)?;
        if !(dir.as_ptr() as usize).is_multiple_of(align_of::<ReflectionBlock>()) {
            return None;
        }
        // SAFETY: `dir` is 4-byte aligned, static, and contains `count` plain integer records.
        let blocks =
            unsafe { core::slice::from_raw_parts(dir.as_ptr().cast::<ReflectionBlock>(), count) };
        Self::from_parts(blocks, payload)
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.blocks.len()
    }

    /// Return the uncompressed bytes of block `index`, inflating and caching it on first access.
    #[inline]
    pub(crate) fn block(&self, index: usize) -> Option<&[u8]> {
        let entry = self.blocks.get(index)?;
        let off = entry.offset as usize;
        let len = (entry.len & !REFLECTION_RAW_BLOCK) as usize;
        if entry.len & REFLECTION_RAW_BLOCK != 0 {
            return self.payload.get(off..off + len);
        }
        let expected = entry.raw_len as usize;
        let slot = self.cache.get(index)?;
        if let Some(buf) = slot.get() {
            return Some(buf.as_ref());
        }
        let input = self.payload.get(off..off + len)?;
        let decoded = crate::account::allocations::shared(|| inflate_zlib(input, expected).map(Vec::into_boxed_slice))?;
        let _ = slot.set(decoded);
        slot.get().map(Box::as_ref)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inflates_compressed_and_borrows_raw_blocks() {
        let raw0 = vec![0xABu8; 4096];
        let mut comp0 = vec![0u8; zlib_rs::compress_bound(raw0.len())];
        let mut enc = zlib_rs::Deflate::new(3, true, 15);
        assert_eq!(
            enc.compress(&raw0, &mut comp0, zlib_rs::DeflateFlush::Finish),
            Ok(zlib_rs::Status::StreamEnd)
        );
        let c0_len = enc.total_out() as u32;
        comp0.truncate(c0_len as usize);
        let raw1 = b"hello world";
        let mut blob = Vec::new();
        blob.extend_from_slice(&2u32.to_le_bytes());
        ReflectionBlock {
            raw_len: raw0.len() as u32,
            offset: 0,
            len: c0_len,
        }
        .write_to(&mut blob);
        ReflectionBlock {
            raw_len: raw1.len() as u32,
            offset: c0_len,
            len: REFLECTION_RAW_BLOCK | raw1.len() as u32,
        }
        .write_to(&mut blob);
        blob.extend_from_slice(&comp0);
        blob.extend_from_slice(raw1);
        let words: Vec<u32> = blob
            .chunks(4)
            .map(|c| {
                let mut a = [0u8; 4];
                a[..c.len()].copy_from_slice(c);
                u32::from_le_bytes(a)
            })
            .collect();
        let leaked_u32: &'static [u32] = Box::leak(words.into_boxed_slice());
        let leaked: &'static [u8] = unsafe {
            core::slice::from_raw_parts(leaked_u32.as_ptr().cast::<u8>(), blob.len())
        };
        let lb = LazyBlocks::from_prefixed(leaked).unwrap();
        assert_eq!(lb.len(), 2);
        assert_eq!(lb.block(0).unwrap(), raw0.as_slice());
        assert_eq!(lb.block(1).unwrap(), raw1.as_slice());
        assert!(lb.block(2).is_none());
    }
}
