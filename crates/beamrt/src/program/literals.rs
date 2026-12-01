use super::{ProgramDesc, RegisterError};
use crate::heap;
use beamc_core::abi;
use beamc_core::abi_names::tables::{
    LiteralAreaHeader, PackedLiteralAreaHeader, LITERAL_OFFSET_TABLE, PACKED_LITERAL_OFFSET_TABLE,
    PACKED_LITERAL_READONLY,
};
use core::mem::size_of;
use std::sync::Mutex;

pub(super) struct LiteralBases {
    pub readonly: u64,
    pub storage: u64,
    pub relative: bool,
}

// Register may be called again for the same static image. References from the
// first registration may already be in use, so only the first call may write.
static MATERIALIZED: Mutex<Vec<u64>> = Mutex::new(Vec::new());

pub(super) unsafe fn register(d: &ProgramDesc, format: u32) -> Result<LiteralBases, RegisterError> {
    let (readonly, storage) = match format {
        PACKED_LITERAL_OFFSET_TABLE => {
            let area = &*(d.literals as *const PackedLiteralAreaHeader);
            materialize(area)?;
            heap::register_literal_area(area.ro_base as usize, area.ro_len as usize);
            heap::register_literal_area(area.storage_base as usize, area.storage_len as usize);
            (area.ro_base, area.storage_base)
        }
        LITERAL_OFFSET_TABLE => {
            let area = &*(d.literals as *const LiteralAreaHeader);
            if area.ro_len != 0 {
                heap::register_literal_area(area.ro_base as usize, area.ro_len as usize);
            }
            let header = size_of::<LiteralAreaHeader>();
            if area.relro_len as usize > header {
                heap::register_literal_area(d.literals + header, area.relro_len as usize - header);
            }
            (area.ro_base, d.literals as u64)
        }
        _ => {
            if d.record_table > d.literals {
                heap::register_literal_area(d.literals, d.record_table - d.literals);
            }
            return Ok(LiteralBases {
                readonly: 0,
                storage: 0,
                relative: false,
            });
        }
    };
    Ok(LiteralBases {
        readonly,
        storage,
        relative: true,
    })
}

unsafe fn materialize(area: &PackedLiteralAreaHeader) -> Result<(), RegisterError> {
    let invalid = || RegisterError("malformed packed literal area".into());
    if area.storage_base == 0
        || area.ro_base == 0
        || !area.storage_base.is_multiple_of(8)
        || !area.ro_base.is_multiple_of(8)
        || !area.storage_len.is_multiple_of(8)
        || !area.ro_len.is_multiple_of(8)
        || area.reserved != 0
    {
        return Err(invalid());
    }
    let mut done = MATERIALIZED.lock().unwrap_or_else(|e| e.into_inner());
    if done.contains(&area.storage_base) {
        return Ok(());
    }
    // The program descriptor guarantees that these dedicated static sections
    // are disjoint and mapped for their full extents.
    let stream = area
        .ro_base
        .checked_add(u64::from(area.ro_len))
        .ok_or_else(invalid)?;
    let encoded = core::slice::from_raw_parts(stream as *const u8, area.encoded_len as usize);
    let words = core::slice::from_raw_parts_mut(
        area.storage_base as *mut u64,
        area.storage_len as usize / 8,
    );
    if restore(encoded, words, area.ro_base, area.ro_len, area.storage_base).is_none() {
        return Err(invalid());
    }
    done.push(area.storage_base);
    Ok(())
}

fn take<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
    let (head, rest) = input.split_first_chunk()?;
    *input = rest;
    Some(*head)
}

fn restore(
    mut encoded: &[u8],
    words: &mut [u64],
    readonly: u64,
    ro_len: u32,
    storage: u64,
) -> Option<()> {
    let mut written = 0;
    for group in words.chunks_mut(64) {
        let mut bitmap = u64::from_le_bytes(take(&mut encoded)?);
        for word in group {
            *word = if bitmap & 1 == 0 {
                u64::from_le_bytes(take(&mut encoded)?)
            } else {
                let pointer = u32::from_le_bytes(take(&mut encoded)?);
                let offset = pointer & !PACKED_LITERAL_READONLY;
                let tag = u64::from(offset) & abi::TAG_PRIMARY_MASK;
                if tag != abi::TAG_PRIMARY_LIST && tag != abi::TAG_PRIMARY_BOXED {
                    return None;
                }
                let (base, limit) = if pointer & PACKED_LITERAL_READONLY != 0 {
                    (readonly, ro_len)
                } else {
                    (storage, written)
                };
                if offset >= limit {
                    return None;
                }
                base.checked_add(u64::from(offset))?
            };
            bitmap >>= 1;
            written += 8;
        }
        if bitmap != 0 {
            return None;
        }
    }
    encoded.is_empty().then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restore_pointer_fields_across_groups() {
        let mut encoded = Vec::new();
        encoded.extend_from_slice(&1u64.to_le_bytes());
        let leaf = (abi::TAG_PRIMARY_BOXED as u32) | PACKED_LITERAL_READONLY;
        encoded.extend_from_slice(&leaf.to_le_bytes());
        for i in 1..64u64 {
            encoded.extend_from_slice(&i.to_le_bytes());
        }
        encoded.extend_from_slice(&1u64.to_le_bytes());
        let prior = 8 + abi::TAG_PRIMARY_LIST as u32;
        encoded.extend_from_slice(&prior.to_le_bytes());
        let mut words = [0; 65];
        assert_eq!(restore(&encoded, &mut words, 0x1000, 8, 0x2000), Some(()));
        assert_eq!(words[0], 0x1002);
        assert_eq!(words[63], 63);
        assert_eq!(words[64], 0x2009);
        assert_eq!(
            restore(&encoded[..encoded.len() - 1], &mut words, 0x1000, 8, 0x2000),
            None
        );
        assert_eq!(restore(&encoded, &mut words, 0x1000, 0, 0x2000), None);
    }
}
