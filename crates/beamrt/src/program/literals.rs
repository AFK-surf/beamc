use super::{ProgramDesc, RegisterError};
use crate::heap;
use beamc_core::abi;
use beamc_core::abi_names::tables::{
    LiteralAreaHeader, PackedLiteralAreaHeader, LITERAL_OFFSET_TABLE,
    PACKED_LITERAL_COLUMN_DEFLATE_TABLE, PACKED_LITERAL_COLUMN_WORDS, PACKED_LITERAL_DEFLATE_TABLE,
    PACKED_LITERAL_OFFSET_TABLE, PACKED_LITERAL_READONLY,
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

pub(super) unsafe fn register(
    d: &ProgramDesc,
    format: u32,
    compact_metadata: bool,
) -> Result<LiteralBases, RegisterError> {
    let (readonly, storage) = match format {
        PACKED_LITERAL_COLUMN_DEFLATE_TABLE if !compact_metadata => {
            return Err(RegisterError(
                "column literals require a compact metadata descriptor".into(),
            ));
        }
        PACKED_LITERAL_OFFSET_TABLE
        | PACKED_LITERAL_DEFLATE_TABLE
        | PACKED_LITERAL_COLUMN_DEFLATE_TABLE => {
            let area = &*(d.literals() as *const PackedLiteralAreaHeader);
            materialize(area, format, &MATERIALIZED, discard_packed_pages)?;
            heap::register_literal_area(area.ro_base as usize, area.ro_len as usize);
            heap::register_literal_area(area.storage_base as usize, area.storage_len as usize);
            (area.ro_base, area.storage_base)
        }
        LITERAL_OFFSET_TABLE => {
            let area = &*(d.literals() as *const LiteralAreaHeader);
            if area.ro_len != 0 {
                heap::register_literal_area(area.ro_base as usize, area.ro_len as usize);
            }
            let header = size_of::<LiteralAreaHeader>();
            if area.relro_len as usize > header {
                heap::register_literal_area(d.literals() + header, area.relro_len as usize - header);
            }
            (area.ro_base, d.literals() as u64)
        }
        _ => {
            if d.record_table() > d.literals() {
                heap::register_literal_area(d.literals(), d.record_table() - d.literals());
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
    format: u32,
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
    let restored = match format {
        PACKED_LITERAL_OFFSET_TABLE => {
            restore(encoded, words, area.ro_base, area.ro_len, area.storage_base)
        }
        PACKED_LITERAL_DEFLATE_TABLE | PACKED_LITERAL_COLUMN_DEFLATE_TABLE => restore_deflate(
            encoded,
            words,
            area.ro_base,
            area.ro_len,
            area.storage_base,
            format == PACKED_LITERAL_COLUMN_DEFLATE_TABLE,
        ),
        _ => None,
    };
    if restored.is_none() {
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
pub(super) fn discard_packed_pages(encoded: &[u8]) {
    let Some(page_size) = crate::sys::memory::page_size() else {
        return;
    };
    let Some(pages) = interior_pages(encoded.as_ptr() as usize, encoded.len(), page_size)
    else {
        return;
    };
    // ProgramDesc keeps the linked image mapped for the lifetime of the
    // process. Require a read-only, file-backed ELF load segment before
    // dropping pages. MADV_DONTNEED on an anonymous buffer would zero it.
    if in_readonly_load_segment(&pages) {
        unsafe {
            crate::sys::memory::madvise(
                pages.start as *mut libc::c_void,
                pages.len(),
                crate::sys::memory::MADV_DONTNEED,
            );
        }
    }
}

#[cfg(not(target_os = "linux"))]
pub(super) fn discard_packed_pages(_: &[u8]) {}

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

trait PackedInput {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]>;
    fn finish(self) -> Option<()>;
}

impl PackedInput for &[u8] {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (head, rest) = self.split_first_chunk()?;
        *self = rest;
        Some(*head)
    }

    fn finish(self) -> Option<()> {
        self.is_empty().then_some(())
    }
}

// Inflate into a bounded scratch buffer. Only the decoded term words are
// written to their final addresses, because packed pointers are narrower.
const INFLATE_CHUNK: usize = 32 * 1024;
#[cfg(target_os = "linux")]
const STREAM_DISCARD_STEP: usize = 256 * 1024;

/// Incrementally discards already-consumed interior pages of a file-backed read-only
/// compressed literal stream during boot so `VmHWM` never records a multi-megabyte
/// transient `RssFile` spike before final `discard_packed_pages`.
struct StreamingDiscard {
    #[cfg(target_os = "linux")]
    next_addr: usize,
    #[cfg(target_os = "linux")]
    end_addr: usize,
    #[cfg(target_os = "linux")]
    page_size: usize,
}

impl StreamingDiscard {
    #[cfg(target_os = "linux")]
    fn new(encoded: &[u8]) -> Self {
        let Some(page_size) = crate::sys::memory::page_size() else {
            return Self { next_addr: 0, end_addr: 0, page_size: 4096 };
        };
        if let Some(pages) = interior_pages(encoded.as_ptr() as usize, encoded.len(), page_size) {
            if in_readonly_load_segment(&pages) {
                return Self {
                    next_addr: pages.start,
                    end_addr: pages.end,
                    page_size,
                };
            }
        }
        Self { next_addr: 0, end_addr: 0, page_size }
    }

    #[cfg(not(target_os = "linux"))]
    fn new(_: &[u8]) -> Self {
        Self {}
    }

    #[cfg(target_os = "linux")]
    #[inline]
    fn advance(&mut self, base: usize, consumed: usize) {
        if self.next_addr >= self.end_addr {
            return;
        }
        let reached = base.saturating_add(consumed).min(self.end_addr);
        let drop_end = reached - reached % self.page_size;
        if drop_end >= self.next_addr.saturating_add(STREAM_DISCARD_STEP) {
            unsafe {
                crate::sys::memory::madvise(
                    self.next_addr as *mut libc::c_void,
                    drop_end - self.next_addr,
                    crate::sys::memory::MADV_DONTNEED,
                );
            }
            self.next_addr = drop_end;
        }
    }

    #[cfg(not(target_os = "linux"))]
    #[inline]
    fn advance(&mut self, _: usize, _: usize) {}
}

struct Inflated<'a> {
    compressed: &'a [u8],
    decoder: zlib_rs::Inflate,
    chunk: [u8; INFLATE_CHUNK],
    pos: usize,
    end: usize,
    finished: bool,
    discard: StreamingDiscard,
}

impl Inflated<'_> {
    fn refill(&mut self) -> Option<()> {
        self.pos = 0;
        self.end = 0;
        while !self.finished {
            let consumed = self.decoder.total_in() as usize;
            let output = self.decoder.total_out();
            let status = self
                .decoder
                .decompress(
                    &self.compressed[consumed..],
                    &mut self.chunk,
                    zlib_rs::InflateFlush::NoFlush,
                )
                .ok()?;
            self.discard.advance(
                self.compressed.as_ptr() as usize,
                self.decoder.total_in() as usize,
            );
            self.end = (self.decoder.total_out() - output) as usize;
            if status == zlib_rs::Status::StreamEnd {
                self.finished = true;
                return (self.decoder.total_in() as usize == self.compressed.len()).then_some(());
            }
            if self.end != 0 {
                return Some(());
            }
            if self.decoder.total_in() as usize == consumed {
                return None;
            }
        }
        Some(())
    }

    #[cold]
    fn take_split<const N: usize>(&mut self) -> Option<[u8; N]> {
        let mut value = [0; N];
        let mut written = 0;
        while written < N {
            let count = (N - written).min(self.end - self.pos);
            value[written..written + count]
                .copy_from_slice(&self.chunk[self.pos..self.pos + count]);
            self.pos += count;
            written += count;
            if written < N {
                self.refill()?;
                if self.end == 0 {
                    return None;
                }
            }
        }
        Some(value)
    }
}

impl PackedInput for Inflated<'_> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        if self.pos + N <= self.end {
            let value = *self.chunk[self.pos..].first_chunk()?;
            self.pos += N;
            Some(value)
        } else {
            self.take_split()
        }
    }

    fn finish(mut self) -> Option<()> {
        if self.pos != self.end {
            return None;
        }
        self.refill()?;
        (self.finished && self.end == 0).then_some(())
    }
}

impl<'a> Inflated<'a> {
    fn new(encoded: &'a [u8]) -> Self {
        Inflated {
            compressed: encoded,
            decoder: zlib_rs::Inflate::new(true, 15),
            chunk: [0; INFLATE_CHUNK],
            pos: 0,
            end: 0,
            finished: false,
            discard: StreamingDiscard::new(encoded),
        }
    }
}

/// The whole stream through the literal decoder's chunks (`inflate_sites`: the differential test).
pub(super) fn inflate_all(encoded: &[u8]) -> Option<Vec<u8>> {
    let mut input = Inflated::new(encoded);
    let mut out = Vec::new();
    loop {
        input.refill()?;
        out.extend_from_slice(&input.chunk[..input.end]);
        if input.finished {
            return Some(out);
        }
    }
}

#[inline(never)]
fn restore_deflate(
    encoded: &[u8],
    words: &mut [u64],
    readonly: u64,
    ro_len: u32,
    storage: u64,
    columns: bool,
) -> Option<()> {
    let input = Inflated::new(encoded);
    if columns {
        restore_columns(input, words, readonly, ro_len, storage)
    } else {
        restore(input, words, readonly, ro_len, storage)
    }
}

fn restore_pointer(
    pointer: u32,
    readonly: u64,
    ro_len: u32,
    storage: u64,
    written: u32,
) -> Option<u64> {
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
    base.checked_add(u64::from(offset))
}

fn restore_columns(
    mut encoded: impl PackedInput,
    words: &mut [u64],
    readonly: u64,
    ro_len: u32,
    storage: u64,
) -> Option<()> {
    let mut written = 0;
    for block in words.chunks_mut(PACKED_LITERAL_COLUMN_WORDS) {
        // Until the low bytes arrive, bit zero is a temporary pointer marker.
        // The literal storage is private during restoration.
        for group in block.chunks_mut(64) {
            let mut bitmap = u64::from_le_bytes(encoded.take()?);
            for word in group {
                *word = bitmap & 1;
                bitmap >>= 1;
            }
            if bitmap != 0 {
                return None;
            }
        }
        for (marker, width) in [(0, 8), (1, 4)] {
            for lane in 1..width {
                let shift = lane * 8;
                for word in block.iter_mut().filter(|word| **word & 1 == marker) {
                    *word |= u64::from(encoded.take::<1>()?[0]) << shift;
                }
            }
        }
        for word in block {
            let is_pointer = *word & 1 != 0;
            let raw = (*word & !0xff) | u64::from(encoded.take::<1>()?[0]);
            *word = if is_pointer {
                restore_pointer(raw as u32, readonly, ro_len, storage, written)?
            } else {
                raw
            };
            written += 8;
        }
    }
    encoded.finish()
}

fn restore(
    mut encoded: impl PackedInput,
    words: &mut [u64],
    readonly: u64,
    ro_len: u32,
    storage: u64,
) -> Option<()> {
    let mut written = 0;
    for group in words.chunks_mut(64) {
        let mut bitmap = u64::from_le_bytes(encoded.take()?);
        for word in group {
            *word = if bitmap & 1 == 0 {
                u64::from_le_bytes(encoded.take()?)
            } else {
                let pointer = u32::from_le_bytes(encoded.take()?);
                restore_pointer(pointer, readonly, ro_len, storage, written)?
            };
            bitmap >>= 1;
            written += 8;
        }
        if bitmap != 0 {
            return None;
        }
    }
    encoded.finish()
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

    fn zlib(encoded: &[u8]) -> Vec<u8> {
        let mut codec = zlib_rs::Deflate::new(1, true, 15);
        let mut out = vec![0; encoded.len() * 2 + 64];
        let status = codec
            .compress(encoded, &mut out, zlib_rs::DeflateFlush::Finish)
            .unwrap();
        assert_eq!(status, zlib_rs::Status::StreamEnd);
        out.truncate(codec.total_out() as usize);
        out
    }

    fn aligned(bytes: &[u8]) -> Vec<u64> {
        bytes
            .chunks(8)
            .map(|part| {
                let mut word = [0; 8];
                word[..part.len()].copy_from_slice(part);
                u64::from_le_bytes(word)
            })
            .collect()
    }

    #[test]
    fn literal_columns_restore_pointer_tags_across_blocks() {
        let immediate: u64 = 0xfedcba9876543203;
        let mut raw = Vec::new();
        for _ in 0..PACKED_LITERAL_COLUMN_WORDS / 64 {
            raw.extend_from_slice(&0u64.to_le_bytes());
        }
        for byte in &immediate.to_le_bytes()[1..] {
            raw.extend(std::iter::repeat_n(*byte, PACKED_LITERAL_COLUMN_WORDS));
        }
        raw.extend(std::iter::repeat_n(
            immediate as u8,
            PACKED_LITERAL_COLUMN_WORDS,
        ));

        // A short final block with one immediate, one read-only pointer and
        // one pointer back into the preceding block.
        let prior = 8 + abi::TAG_PRIMARY_LIST as u32;
        let leaf = abi::TAG_PRIMARY_BOXED as u32 | PACKED_LITERAL_READONLY;
        raw.extend_from_slice(&6u64.to_le_bytes());
        raw.extend_from_slice(&immediate.to_le_bytes()[1..]);
        for lane in 1..4 {
            raw.push(leaf.to_le_bytes()[lane]);
            raw.push(prior.to_le_bytes()[lane]);
        }
        raw.extend_from_slice(&[immediate as u8, leaf as u8, prior as u8]);

        let mut words = vec![0; PACKED_LITERAL_COLUMN_WORDS + 3];
        let encoded = zlib(&raw);
        assert_eq!(
            restore_deflate(&encoded, &mut words, 0x1000, 8, 0x2000, true),
            Some(())
        );
        assert!(words[..PACKED_LITERAL_COLUMN_WORDS]
            .iter()
            .all(|&x| x == immediate));
        assert_eq!(
            &words[PACKED_LITERAL_COLUMN_WORDS..],
            &[immediate, 0x1002, 0x2009]
        );

        assert_eq!(
            restore_columns(&raw[..raw.len() - 1], &mut words, 0x1000, 8, 0x2000),
            None
        );
        *raw.last_mut().unwrap() = 0;
        assert_eq!(
            restore_columns(raw.as_slice(), &mut words, 0x1000, 8, 0x2000),
            None
        );
    }

    #[test]
    fn failed_restore_retains_input_for_retry() {
        let encoded = [0, 42];
        let mut storage = [0];
        let mut area = packed_area(&encoded, &mut storage);
        let materialized = Mutex::new(Vec::new());
        area.encoded_len -= 1;
        let result = unsafe {
            materialize(&area, PACKED_LITERAL_OFFSET_TABLE, &materialized, |_| {
                panic!("discard after error")
            })
        };
        assert!(result.is_err());
        assert!(materialized.lock().unwrap().is_empty());

        area.encoded_len += 1;
        unsafe { materialize(&area, PACKED_LITERAL_OFFSET_TABLE, &materialized, |_| {}) }.unwrap();
        assert_eq!(storage, [42]);
    }

    #[test]
    fn invalid_deflate_does_not_publish_or_discard_and_can_retry() {
        let mut raw = Vec::new();
        raw.extend_from_slice(&0u64.to_le_bytes());
        raw.extend_from_slice(&42u64.to_le_bytes());
        let valid = zlib(&raw);
        let mut trailing = valid.clone();
        trailing.push(0);
        let mut corrupt = valid.clone();
        *corrupt.last_mut().unwrap() ^= 1;
        let mut extra_word = raw.clone();
        extra_word.extend_from_slice(&0u64.to_le_bytes());
        let mut bad_pointer = 1u64.to_le_bytes().to_vec();
        bad_pointer.extend_from_slice(&0u32.to_le_bytes());
        let malformed = [
            trailing,
            corrupt,
            valid[..valid.len() - 1].to_vec(),
            zlib(&extra_word),
            zlib(&bad_pointer),
        ];
        let mut storage = [0];
        let materialized = Mutex::new(Vec::new());
        for bytes in malformed {
            let encoded = aligned(&bytes);
            let mut area = packed_area(&encoded, &mut storage);
            area.encoded_len = bytes.len() as u32;
            let result = unsafe {
                materialize(&area, PACKED_LITERAL_DEFLATE_TABLE, &materialized, |_| {
                    panic!("discard after error")
                })
            };
            assert!(result.is_err());
            assert!(materialized.lock().unwrap().is_empty());
        }

        let encoded = aligned(&valid);
        let mut area = packed_area(&encoded, &mut storage);
        area.encoded_len = valid.len() as u32;
        unsafe {
            materialize(
                &area,
                PACKED_LITERAL_DEFLATE_TABLE,
                &materialized,
                |removed| assert_eq!(removed, valid),
            )
        }
        .unwrap();
        assert_eq!(storage, [42]);
    }

    #[test]
    fn concurrent_and_repeated_registration_discards_only_once() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        #[cfg(not(target_arch = "wasm32"))]
        use std::sync::Barrier;

        let mut storage = [0];
        let mut raw = Vec::new();
        raw.extend_from_slice(&0u64.to_le_bytes());
        raw.extend_from_slice(&42u64.to_le_bytes());
        let stream = zlib(&raw);
        let encoded = aligned(&stream);
        let mut area = packed_area(&encoded, &mut storage);
        area.encoded_len = stream.len() as u32;
        let materialized = Mutex::new(Vec::new());
        let discards = AtomicUsize::new(0);
        let register = || unsafe {
            materialize(
                &area,
                PACKED_LITERAL_DEFLATE_TABLE,
                &materialized,
                |bytes| {
                    assert_eq!(bytes, stream);
                    discards.fetch_add(1, Ordering::Relaxed);
                },
            )
            .unwrap();
        };
        #[cfg(not(target_arch = "wasm32"))]
        {
            let start = Barrier::new(4);
            std::thread::scope(|scope| {
                for _ in 0..4 {
                    scope.spawn(|| {
                        start.wait();
                        register();
                    });
                }
            });
        }
        #[cfg(target_arch = "wasm32")]
        register();
        assert_eq!(discards.load(Ordering::Relaxed), 1);
        assert_eq!(storage, [42]);

        // A second registration must not try to decode this empty stream.
        area.encoded_len = 0;
        unsafe {
            materialize(&area, PACKED_LITERAL_DEFLATE_TABLE, &materialized, |_| {
                panic!("repeated discard")
            })
        }
        .unwrap();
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
        assert_eq!(
            restore(encoded.as_slice(), &mut words, 0x1000, 8, 0x2000),
            Some(())
        );
        assert_eq!(words[0], 0x1002);
        assert_eq!(words[63], 63);
        assert_eq!(words[64], 0x2009);
        assert_eq!(
            restore(&encoded[..encoded.len() - 1], &mut words, 0x1000, 8, 0x2000),
            None
        );
        assert_eq!(
            restore(encoded.as_slice(), &mut words, 0x1000, 0, 0x2000),
            None
        );
    }

    #[test]
    fn inflate_restores_words_and_pointers_across_chunks() {
        let mut packed = Vec::new();
        let mut expected = Vec::new();
        for group in 0..63 {
            packed.extend_from_slice(&u64::from(group == 0).to_le_bytes());
            for slot in 0..64 {
                if group == 0 && slot == 0 {
                    let leaf = (abi::TAG_PRIMARY_BOXED as u32) | PACKED_LITERAL_READONLY;
                    packed.extend_from_slice(&leaf.to_le_bytes());
                    expected.push(0x1002);
                } else {
                    let value = 64 * group + slot;
                    packed.extend_from_slice(&(value as u64).to_le_bytes());
                    expected.push(value as u64);
                }
            }
        }
        packed.extend_from_slice(&2u64.to_le_bytes());
        assert_eq!(packed.len(), INFLATE_CHUNK - 4);
        // This word straddles the chunk boundary. The following pointer
        // targets a word restored from the preceding chunk.
        packed.extend_from_slice(&0x1122334455667788u64.to_le_bytes());
        let prior = 8 + abi::TAG_PRIMARY_LIST as u32;
        packed.extend_from_slice(&prior.to_le_bytes());
        expected.extend_from_slice(&[0x1122334455667788, 0x2009]);
        let mut words = vec![0; expected.len()];
        let stream = zlib(&packed);
        assert_eq!(
            restore_deflate(&stream, &mut words, 0x1000, 8, 0x2000, false),
            Some(())
        );
        assert_eq!(words, expected);
    }
}
