//! Stream the directory at startup. Registered strings borrow the mapped name pool.

use super::literals::discard_packed_pages;
use super::{ProgramDesc, RegisterError};
use crate::lazy_blocks::inflate_zlib;
use beamc_core::abi_names::tables::{
    PackedAtomHeader, TableHeader, PACKED_ATOMS_DEFLATED_DIR,
};
use std::borrow::Cow;

pub(super) struct PackedAtoms {
    count: usize,
    directory: Cow<'static, [u8]>,
    raw_dir_mapped: &'static [u8],
    pool: &'static [u8],
}

pub(super) unsafe fn register(d: &ProgramDesc) -> Result<(), RegisterError> {
    let invalid = || RegisterError("invalid packed atom table".into());
    let span = d
        .stackmap_table()
        .checked_sub(d.atom_table())
        .ok_or_else(invalid)?;
    let packed = PackedAtoms::from_raw(d.atom_table(), span).ok_or_else(invalid)?;
    crate::atom::register_static_program_atoms(packed.names()).map_err(RegisterError)?;
    discard_packed_pages(packed.raw_dir_mapped);
    Ok(())
}

impl PackedAtoms {
    pub(super) unsafe fn from_raw(addr: usize, span: usize) -> Option<Self> {
        let fixed = size_of::<TableHeader>() + size_of::<PackedAtomHeader>();
        if span < fixed {
            return None;
        }
        let table = addr as *const TableHeader;
        let count = (*table).count as usize;
        let extra = (*table).extra;
        let header = table.add(1).cast::<PackedAtomHeader>();
        let dir_len = (*header).directory_len as usize;
        let name_bytes = (*header).name_bytes as usize;
        if count > crate::atom::MAX_ATOMS {
            return None;
        }
        let start = header.add(1).cast::<u8>();
        let (directory, raw_dir_mapped, pool) = if extra == PACKED_ATOMS_DEFLATED_DIR {
            if fixed.checked_add(4)?.checked_add(dir_len)?.checked_add(name_bytes)? > span {
                return None;
            }
            let raw_dir_len = u32::from_le_bytes(*core::slice::from_raw_parts(start, 4).first_chunk()?) as usize;
            let comp = core::slice::from_raw_parts(start.add(4), dir_len);
            let pool = core::slice::from_raw_parts(start.add(4 + dir_len), name_bytes);
            let inflated = inflate_zlib(comp, raw_dir_len)?;
            (Cow::Owned(inflated), comp, pool)
        } else {
            if fixed.checked_add(dir_len)?.checked_add(name_bytes)? > span {
                return None;
            }
            let dir = core::slice::from_raw_parts(start, dir_len);
            let pool = core::slice::from_raw_parts(start.add(dir_len), name_bytes);
            (Cow::Borrowed(dir), dir, pool)
        };
        let packed = Self {
            count,
            directory,
            raw_dir_mapped,
            pool,
        };
        // Validate before publishing any atom ids. The second pass uses the same
        // immutable directory and never stores a temporary table.
        let mut iter = packed.cursor();
        for _ in 0..count {
            core::str::from_utf8(iter.read_name()?).ok()?;
        }
        if iter.next_offset != pool.len() {
            return None;
        }
        if !iter.input.is_empty() {
            return None;
        }
        Some(packed)
    }

    pub(super) fn names(&self) -> impl ExactSizeIterator<Item = &'static str> + '_ {
        let mut iter = self.cursor();
        (0..self.count).map(move |_| {
            let name = iter.read_name().expect("prevalidated atom directory");
            // The directory and name pool were validated together above.
            unsafe { core::str::from_utf8_unchecked(name) }
        })
    }

    fn cursor(&self) -> Cursor<'_> {
        Cursor {
            input: self.directory.as_ref(),
            pool: self.pool,
            next_offset: 0,
        }
    }
}

struct Cursor<'a> {
    input: &'a [u8],
    pool: &'static [u8],
    next_offset: usize,
}

impl Cursor<'_> {
    fn read_name(&mut self) -> Option<&'static [u8]> {
        // Even directory codes describe the next sequential name. Odd codes
        // select a prefix or suffix of a name already in the read-only pool.
        let code = self.uleb128()?;
        let len = (code >> 1) as usize;
        let start = if code & 1 != 0 {
            self.uleb128()? as usize
        } else {
            let start = self.next_offset;
            self.next_offset = start.checked_add(len)?;
            start
        };
        self.pool.get(start..start.checked_add(len)?)
    }

    fn uleb128(&mut self) -> Option<u32> {
        let mut value = 0;
        for shift in (0..32).step_by(7) {
            let (&byte, rest) = self.input.split_first()?;
            self.input = rest;
            if shift == 28 && byte > 15 {
                return None;
            }
            value |= u32::from(byte & 127) << shift;
            if byte < 128 {
                return Some(value);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::abi_names::tables::PACKED_ATOMS;

    fn image(count: u32, directory: &[u8], pool: &[u8]) -> (&'static [u64], usize) {
        let mut bytes = Vec::new();
        TableHeader {
            count,
            extra: PACKED_ATOMS,
        }
        .write_to(&mut bytes);
        PackedAtomHeader {
            directory_len: directory.len() as u32,
            name_bytes: pool.len() as u32,
        }
        .write_to(&mut bytes);
        bytes.extend_from_slice(directory);
        bytes.extend_from_slice(pool);
        let size = bytes.len();
        bytes.resize(size.next_multiple_of(8), 0);
        let words: Vec<_> = bytes
            .as_chunks::<8>()
            .0
            .iter()
            .copied()
            .map(u64::from_le_bytes)
            .collect();
        (Box::leak(words.into_boxed_slice()), size)
    }

    #[test]
    fn streams_aliases_and_consecutive_names_in_atom_id_order() {
        let (words, size) = image(5, &[11, 0, 12, 3, 5, 2, 1, 0], "caféZz".as_bytes());
        let addr = words.as_ptr() as usize;
        let names = unsafe { PackedAtoms::from_raw(addr, size) }.unwrap();
        assert_eq!(
            names.names().collect::<Vec<_>>(),
            ["café", "caféZ", "Z", "z", ""]
        );
        assert!(unsafe { PackedAtoms::from_raw(addr, size - 1) }.is_none());
    }

    #[test]
    fn rejects_invalid_utf8_alias_and_extra_directory_bytes() {
        for (directory, pool) in [
            (&[3, 0][..], "é".as_bytes()),
            (&[3, 5][..], b"z"),
            (&[2, 0][..], b"z"),
            (&[128, 128, 128, 128, 16][..], b""),
        ] {
            let (words, size) = image(1, directory, pool);
            assert!(unsafe { PackedAtoms::from_raw(words.as_ptr() as usize, size) }.is_none());
        }
    }
}
