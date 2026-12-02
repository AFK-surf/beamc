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
            materialize(area, &MATERIALIZED, discard_packed_pages)?;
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

unsafe fn materialize(
    area: &PackedLiteralAreaHeader,
    materialized: &Mutex<Vec<u64>>,
    discard: impl FnOnce(&[u8]),
) -> Result<(), RegisterError> {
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
    let mut done = materialized.lock().unwrap_or_else(|e| e.into_inner());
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
    // Only the restored storage and read-only leaves are published. A later
    // registration takes the same lock and skips decoding this stream.
    drop(done);
    discard(encoded);
    Ok(())
}

#[cfg(target_os = "linux")]
fn discard_packed_pages(encoded: &[u8]) {
    let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    if page_size <= 0 {
        return;
    }
    let Some(pages) = interior_pages(encoded.as_ptr() as usize, encoded.len(), page_size as usize)
    else {
        return;
    };
    // ProgramDesc keeps the linked image mapped for the lifetime of the
    // process. Require a read-only, file-backed ELF load segment before
    // dropping pages. MADV_DONTNEED on an anonymous buffer would zero it.
    if in_readonly_load_segment(&pages) {
        unsafe {
            libc::madvise(
                pages.start as *mut libc::c_void,
                pages.len(),
                libc::MADV_DONTNEED,
            );
        }
    }
}

#[cfg(not(target_os = "linux"))]
fn discard_packed_pages(_: &[u8]) {}

#[cfg(target_os = "linux")]
fn interior_pages(start: usize, len: usize, page_size: usize) -> Option<core::ops::Range<usize>> {
    let end = start.checked_add(len)?;
    let start = start.checked_add((page_size - start % page_size) % page_size)?;
    let end = end - end % page_size;
    (start < end).then_some(start..end)
}

#[cfg(target_os = "linux")]
fn in_readonly_load_segment(pages: &core::ops::Range<usize>) -> bool {
    unsafe extern "C" fn contains(
        info: *mut libc::dl_phdr_info,
        _: libc::size_t,
        data: *mut libc::c_void,
    ) -> libc::c_int {
        let info = &*info;
        let pages = &*data.cast::<core::ops::Range<usize>>();
        for index in 0..usize::from(info.dlpi_phnum) {
            let segment = &*info.dlpi_phdr.add(index);
            if segment.p_type != libc::PT_LOAD
                || segment.p_flags & (libc::PF_R | libc::PF_W) != libc::PF_R
            {
                continue;
            }
            let start = (info.dlpi_addr as usize).checked_add(segment.p_vaddr as usize);
            if start.is_some_and(|start| {
                start <= pages.start
                    && start
                        .checked_add(segment.p_filesz as usize)
                        .is_some_and(|end| pages.end <= end)
            }) {
                return 1;
            }
        }
        0
    }
    unsafe {
        libc::dl_iterate_phdr(Some(contains), core::ptr::from_ref(pages).cast_mut().cast()) != 0
    }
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

    fn packed_area(encoded: &[u64], storage: &mut [u64]) -> PackedLiteralAreaHeader {
        PackedLiteralAreaHeader {
            ro_base: encoded.as_ptr() as u64,
            storage_base: storage.as_mut_ptr() as u64,
            ro_len: 0,
            storage_len: size_of_val(storage) as u32,
            encoded_len: size_of_val(encoded) as u32,
            reserved: 0,
        }
    }

    #[test]
    fn failed_restore_retains_input_for_retry() {
        let encoded = [0, 42];
        let mut storage = [0];
        let mut area = packed_area(&encoded, &mut storage);
        let materialized = Mutex::new(Vec::new());
        area.encoded_len -= 1;
        let result =
            unsafe { materialize(&area, &materialized, |_| panic!("discard after error")) };
        assert!(result.is_err());
        assert!(materialized.lock().unwrap().is_empty());

        area.encoded_len += 1;
        unsafe { materialize(&area, &materialized, |_| {}) }.unwrap();
        assert_eq!(storage, [42]);
    }

    #[test]
    fn concurrent_and_repeated_registration_discards_only_once() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Barrier;

        let mut storage = [0];
        let encoded = [0, 42];
        let mut area = packed_area(&encoded, &mut storage);
        let materialized = Mutex::new(Vec::new());
        let discards = AtomicUsize::new(0);
        let start = Barrier::new(4);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    start.wait();
                    unsafe {
                        materialize(&area, &materialized, |_| {
                            discards.fetch_add(1, Ordering::Relaxed);
                        })
                    }
                    .unwrap();
                });
            }
        });
        assert_eq!(discards.load(Ordering::Relaxed), 1);
        assert_eq!(storage, [42]);

        // A second registration must not try to decode this empty stream.
        area.encoded_len = 0;
        unsafe { materialize(&area, &materialized, |_| panic!("repeated discard")) }.unwrap();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn interior_pages_exclude_partial_boundaries() {
        assert_eq!(interior_pages(1, 4095, 4096), None);
        assert_eq!(interior_pages(4096, 4096, 4096), Some(4096..8192));
        assert_eq!(interior_pages(4095, 8194, 4096), Some(4096..12288));
        assert_eq!(interior_pages(4097, 16383, 4096), Some(8192..20480));
        assert_eq!(interior_pages(usize::MAX - 7, 16, 4096), None);
        assert_eq!(interior_pages(usize::MAX - 7, 7, 4096), None);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn only_readonly_elf_pages_are_discardable() {
        let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let buffer = vec![0xab; page_size * 3];
        let pages = interior_pages(buffer.as_ptr() as usize, buffer.len(), page_size).unwrap();
        assert!(!in_readonly_load_segment(&pages));
        discard_packed_pages(&buffer);
        assert!(buffer.iter().all(|&byte| byte == 0xab));

        const MAX_PAGE_SIZE: usize = 65536;
        #[repr(align(65536))]
        struct Aligned([u8; MAX_PAGE_SIZE]);
        static READONLY: Aligned = Aligned([0xcd; MAX_PAGE_SIZE]);
        let bytes = std::hint::black_box(&READONLY.0);
        let pages = interior_pages(bytes.as_ptr() as usize, bytes.len(), page_size).unwrap();
        assert!(in_readonly_load_segment(&pages));
        discard_packed_pages(bytes);
        assert!(bytes.iter().all(|&byte| byte == 0xcd));
    }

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
