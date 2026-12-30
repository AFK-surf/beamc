//! Read linked reflection blocks without retaining decoded data after a query.

use beamc_core::abi_names::tables::{
    ReflectionBlock, REFLECTION_BLOCK_BYTES, REFLECTION_RAW_BLOCK,
};
use std::borrow::Cow;
use std::ops::Range;

#[derive(Clone, Copy, Debug)]
pub(super) enum ReflectionData {
    Flat(&'static [u8]),
    Packed {
        blocks: &'static [ReflectionBlock],
        payload: &'static [u8],
        raw_len: usize,
    },
}

pub(super) struct ReflectionBytes {
    data: Cow<'static, [u8]>,
    range: Range<usize>,
}

impl ReflectionBytes {
    pub(super) fn as_slice(&self) -> &[u8] {
        &self.data[self.range.clone()]
    }
}

impl ReflectionData {
    pub(super) fn packed(bytes: &'static [u8]) -> Option<Self> {
        let count = u32::from_le_bytes(*bytes.first_chunk()?) as usize;
        let directory_len = count.checked_mul(size_of::<ReflectionBlock>())?;
        let (directory, payload) = bytes.get(4..)?.split_at_checked(directory_len)?;
        if !(directory.as_ptr() as usize).is_multiple_of(align_of::<ReflectionBlock>()) {
            return None;
        }
        // These are complete aligned integer-only records in the static image.
        let blocks = unsafe {
            std::slice::from_raw_parts(directory.as_ptr().cast::<ReflectionBlock>(), count)
        };
        let (last, prefix) = blocks.split_last()?;
        if !(1..=REFLECTION_BLOCK_BYTES).contains(&(last.raw_len as usize))
            || prefix
                .iter()
                .any(|b| b.raw_len as usize != REFLECTION_BLOCK_BYTES)
        {
            return None;
        }
        let raw_len = prefix
            .len()
            .checked_mul(REFLECTION_BLOCK_BYTES)?
            .checked_add(last.raw_len as usize)?;
        Some(Self::Packed {
            blocks,
            payload,
            raw_len,
        })
    }

    pub(super) fn range(self, range: Range<usize>) -> Option<ReflectionBytes> {
        let (blocks, payload, raw_len) = match self {
            Self::Flat(data) => {
                return Some(ReflectionBytes {
                    data: Cow::Borrowed(data.get(range.clone())?),
                    range: 0..range.len(),
                })
            }
            Self::Packed {
                blocks,
                payload,
                raw_len,
            } => (blocks, payload, raw_len),
        };
        if range.start > range.end || range.end > raw_len {
            return None;
        }
        let length = range.len();
        if length == 0 {
            return Some(ReflectionBytes {
                data: Cow::Borrowed(&[]),
                range: 0..0,
            });
        }
        let first = range.start / REFLECTION_BLOCK_BYTES;
        let last = (range.end - 1) / REFLECTION_BLOCK_BYTES;
        if first == last {
            let data = block(payload, blocks.get(first)?)?;
            let start = range.start % REFLECTION_BLOCK_BYTES;
            return Some(ReflectionBytes {
                data,
                range: start..start + length,
            });
        }
        // Only records crossing a block boundary need a contiguous copy.
        let mut result = Vec::new();
        result.try_reserve_exact(length).ok()?;
        for index in first..=last {
            let position = index * REFLECTION_BLOCK_BYTES;
            let data = block(payload, blocks.get(index)?)?;
            let start = range.start.saturating_sub(position);
            let end = (range.end - position).min(data.len());
            result.extend_from_slice(data.get(start..end)?);
        }
        Some(ReflectionBytes {
            data: Cow::Owned(result),
            range: 0..length,
        })
    }
}

fn block(payload: &'static [u8], entry: &ReflectionBlock) -> Option<Cow<'static, [u8]>> {
    let offset = entry.offset as usize;
    let len = (entry.len & !REFLECTION_RAW_BLOCK) as usize;
    let expected = entry.raw_len as usize;
    let input = payload.get(offset..offset.checked_add(len)?)?;
    if entry.len & REFLECTION_RAW_BLOCK != 0 {
        return (len == expected).then_some(Cow::Borrowed(input));
    }
    decode(input, expected).map(Cow::Owned)
}

#[cold]
pub(super) fn decode(input: &[u8], len: usize) -> Option<Vec<u8>> {
    let mut output = vec![0; len + 1];
    let mut inflater = zlib_rs::Inflate::new(true, 15);
    let status = inflater
        .decompress(input, &mut output, zlib_rs::InflateFlush::Finish)
        .ok()?;
    if status != zlib_rs::Status::StreamEnd
        || inflater.total_in() as usize != input.len()
        || inflater.total_out() as usize != len
    {
        return None;
    }
    output.truncate(len);
    Some(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_a_module_across_compressed_and_raw_blocks() {
        let raw = vec![42; REFLECTION_BLOCK_BYTES];
        let mut compressed = vec![0; zlib_rs::compress_bound(raw.len())];
        let mut encoder = zlib_rs::Deflate::new(1, true, 15);
        assert_eq!(
            encoder.compress(&raw, &mut compressed, zlib_rs::DeflateFlush::Finish),
            Ok(zlib_rs::Status::StreamEnd)
        );
        let encoded_len = encoder.total_out() as u32;
        compressed.truncate(encoded_len as usize);
        compressed.extend_from_slice(b"info");
        let payload = Box::leak(compressed.into_boxed_slice());
        let blocks = Box::leak(Box::new([
            ReflectionBlock {
                raw_len: REFLECTION_BLOCK_BYTES as u32,
                offset: 0,
                len: encoded_len,
            },
            ReflectionBlock {
                raw_len: 4,
                offset: encoded_len,
                len: REFLECTION_RAW_BLOCK | 4,
            },
        ]));
        let end = REFLECTION_BLOCK_BYTES;
        let table = ReflectionData::Packed {
            blocks,
            payload,
            raw_len: end + 4,
        };
        assert_eq!(table.range(end - 2..end + 4).unwrap().as_slice(), b"**info");
        assert_eq!(table.range(end..end + 4).unwrap().as_slice(), b"info");
        assert!(table.range(end..end + 5).is_none());
        let truncated = ReflectionData::Packed {
            blocks,
            payload: &payload[..4],
            raw_len: end,
        };
        assert!(truncated.range(end - 1..end).is_none());
        assert!(decode(&payload[..encoded_len as usize], end - 1).is_none());
    }
}
