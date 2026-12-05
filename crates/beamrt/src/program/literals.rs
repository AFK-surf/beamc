use super::{ProgramDesc, RegisterError};
use crate::heap;
use beamc_core::abi;
use beamc_core::abi_names::tables::{
    LiteralAreaHeader, PackedLiteralAreaHeader, LITERAL_OFFSET_TABLE,
    PACKED_LITERAL_COLUMN_DEFLATE_TABLE, PACKED_LITERAL_COLUMN_WORDS, PACKED_LITERAL_DEFLATE_TABLE,
    PACKED_LITERAL_LAZY_PURE_FLAG, PACKED_LITERAL_OFFSET_TABLE, PACKED_LITERAL_READONLY,
    PURE_LITERAL_BLOCKS_MAGIC, PURE_LITERAL_BLOCK_RAW_FLAG,
};
use core::cell::UnsafeCell;
use core::mem::size_of;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};
use std::sync::{Mutex, Once};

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
    let lazy_pure = (format & PACKED_LITERAL_LAZY_PURE_FLAG) != 0;
    let base_format = format & !PACKED_LITERAL_LAZY_PURE_FLAG;
    let (readonly, storage) = match base_format {
        PACKED_LITERAL_COLUMN_DEFLATE_TABLE if !compact_metadata => {
            return Err(RegisterError(
                "column literals require a compact metadata descriptor".into(),
            ));
        }
        PACKED_LITERAL_OFFSET_TABLE
        | PACKED_LITERAL_DEFLATE_TABLE
        | PACKED_LITERAL_COLUMN_DEFLATE_TABLE => {
            if lazy_pure && !compact_metadata {
                return Err(RegisterError(
                    "lazy pure literals require a compact metadata descriptor".into(),
                ));
            }
            let area = &*(d.literals as *const PackedLiteralAreaHeader);
            materialize_with_record(
                area,
                format,
                d.record_table,
                &MATERIALIZED,
                discard_packed_pages,
            )?;
            heap::register_literal_area(area.ro_base as usize, area.ro_len as usize);
            heap::register_literal_area(area.storage_base as usize, area.storage_len as usize);
            (area.ro_base, area.storage_base)
        }
        LITERAL_OFFSET_TABLE if !lazy_pure => {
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

#[cfg(test)]
unsafe fn materialize(
    area: &PackedLiteralAreaHeader,
    format: u32,
    materialized: &Mutex<Vec<u64>>,
    discard: impl FnOnce(&[u8]),
) -> Result<(), RegisterError> {
    materialize_with_record(area, format, 0, materialized, discard)
}

unsafe fn materialize_with_record(
    area: &PackedLiteralAreaHeader,
    format: u32,
    record_table: usize,
    materialized: &Mutex<Vec<u64>>,
    discard: impl FnOnce(&[u8]),
) -> Result<(), RegisterError> {
    let invalid = || RegisterError("malformed packed literal area".into());
    let lazy_pure = (format & PACKED_LITERAL_LAZY_PURE_FLAG) != 0;
    let base_format = format & !PACKED_LITERAL_LAZY_PURE_FLAG;
    if area.storage_base == 0
        || area.ro_base == 0
        || !area.storage_base.is_multiple_of(8)
        || !area.ro_base.is_multiple_of(8)
        || !area.storage_len.is_multiple_of(8)
        || !area.ro_len.is_multiple_of(8)
        || (!lazy_pure && area.reserved != 0)
        || (lazy_pure && (area.reserved == 0 || record_table == 0))
    {
        return Err(invalid());
    }
    let mut done = materialized.lock().unwrap_or_else(|e| e.into_inner());
    if done.contains(&area.storage_base) {
        return Ok(());
    }
    let (encoded, pure_blob) = if lazy_pure {
        let compound_padded = (area.encoded_len as usize).next_multiple_of(8);
        let pure_padded = (area.reserved as usize).next_multiple_of(8);
        let compound_start = record_table.checked_sub(compound_padded).ok_or_else(invalid)?;
        let pure_start = compound_start.checked_sub(pure_padded).ok_or_else(invalid)?;
        let encoded = core::slice::from_raw_parts(compound_start as *const u8, area.encoded_len as usize);
        let pure = core::slice::from_raw_parts(pure_start as *const u8, area.reserved as usize);
        validate_pure_blocks(pure, area.ro_len).ok_or_else(invalid)?;
        (encoded, Some(pure))
    } else {
        // The program descriptor guarantees that these dedicated static sections
        // are disjoint and mapped for their full extents.
        let stream = area
            .ro_base
            .checked_add(u64::from(area.ro_len))
            .ok_or_else(invalid)?;
        (
            core::slice::from_raw_parts(stream as *const u8, area.encoded_len as usize),
            None,
        )
    };
    let words = core::slice::from_raw_parts_mut(
        area.storage_base as *mut u64,
        area.storage_len as usize / 8,
    );
    let restored = match base_format {
        PACKED_LITERAL_OFFSET_TABLE => {
            restore(encoded, words, area.ro_base, area.ro_len, area.storage_base)
        }
        PACKED_LITERAL_DEFLATE_TABLE | PACKED_LITERAL_COLUMN_DEFLATE_TABLE => restore_deflate(
            encoded,
            words,
            area.ro_base,
            area.ro_len,
            area.storage_base,
            base_format == PACKED_LITERAL_COLUMN_DEFLATE_TABLE,
        ),
        _ => None,
    };
    if restored.is_none() {
        return Err(invalid());
    }
    if let Some(pure) = pure_blob {
        install_lazy_pure_literals(area.ro_base as usize, area.ro_len as usize, pure)
            .ok_or_else(invalid)?;
    }
    done.push(area.storage_base);
    // Only the restored storage and read-only leaves are published. A later
    // registration takes the same lock and skips decoding this stream.
    drop(done);
    discard(encoded);
    Ok(())
}

struct PureBlocksMeta {
    block_size: usize,
    num_blocks: usize,
    raw_len: usize,
    payload_offset: usize,
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let s: [u8; 4] = bytes.get(offset..offset + 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(s))
}

fn validate_pure_blocks(blob: &[u8], expected_raw_len: u32) -> Option<PureBlocksMeta> {
    if blob.len() < 16 {
        return None;
    }
    let magic = read_u32_le(blob, 0)?;
    if magic != PURE_LITERAL_BLOCKS_MAGIC {
        return None;
    }
    let block_size = read_u32_le(blob, 4)? as usize;
    let num_blocks = read_u32_le(blob, 8)? as usize;
    let raw_len = read_u32_le(blob, 12)?;
    if !block_size.is_power_of_two()
        || !(4096..=65536).contains(&block_size)
        || raw_len == 0
        || raw_len != expected_raw_len
        || num_blocks != (raw_len as usize).div_ceil(block_size)
    {
        return None;
    }
    let dir_bytes = num_blocks.checked_add(1)?.checked_mul(4)?;
    let payload_offset = 16usize.checked_add(dir_bytes)?;
    if blob.len() < payload_offset {
        return None;
    }
    let payload_len = blob.len() - payload_offset;
    let first = read_u32_le(blob, 16)? & !PURE_LITERAL_BLOCK_RAW_FLAG;
    if first != 0 {
        return None;
    }
    let mut prev = 0usize;
    for b in 0..num_blocks {
        let entry = read_u32_le(blob, 16 + b * 4)?;
        let is_raw = (entry & PURE_LITERAL_BLOCK_RAW_FLAG) != 0;
        let start = (entry & !PURE_LITERAL_BLOCK_RAW_FLAG) as usize;
        let next = (read_u32_le(blob, 16 + (b + 1) * 4)? & !PURE_LITERAL_BLOCK_RAW_FLAG) as usize;
        if start != prev || next < start || next > payload_len {
            return None;
        }
        let expected = ((raw_len as usize) - b * block_size).min(block_size);
        if is_raw && (next - start) != expected {
            return None;
        }
        prev = next;
    }
    if prev != payload_len {
        return None;
    }
    Some(PureBlocksMeta {
        block_size,
        num_blocks,
        raw_len: raw_len as usize,
        payload_offset,
    })
}

fn inflate_one_pure_block(
    inflater: &mut zlib_rs::Inflate,
    blob: &[u8],
    meta: &PureBlocksMeta,
    block_idx: usize,
    dest: &mut [u8],
) -> bool {
    let Some(entry) = read_u32_le(blob, 16 + block_idx * 4) else {
        return false;
    };
    let Some(next_entry) = read_u32_le(blob, 16 + (block_idx + 1) * 4) else {
        return false;
    };
    let is_raw = (entry & PURE_LITERAL_BLOCK_RAW_FLAG) != 0;
    let start = (entry & !PURE_LITERAL_BLOCK_RAW_FLAG) as usize;
    let end = (next_entry & !PURE_LITERAL_BLOCK_RAW_FLAG) as usize;
    let expected = (meta.raw_len - block_idx * meta.block_size).min(meta.block_size);
    if dest.len() < expected {
        return false;
    }
    let Some(src) = blob.get(meta.payload_offset + start..meta.payload_offset + end) else {
        return false;
    };
    if is_raw {
        if src.len() != expected {
            return false;
        }
        dest[..expected].copy_from_slice(src);
    } else {
        inflater.reset(false);
        let Ok(status) = inflater.decompress(src, &mut dest[..expected], zlib_rs::InflateFlush::Finish) else {
            return false;
        };
        if status != zlib_rs::Status::StreamEnd
            || inflater.total_in() as usize != src.len()
            || inflater.total_out() as usize != expected
        {
            return false;
        }
    }
    if dest.len() > expected {
        dest[expected..].fill(0);
    }
    true
}

unsafe fn eager_inflate_pure_blocks(ro_base: usize, ro_len: usize, blob: &[u8]) -> Option<()> {
    let meta = validate_pure_blocks(blob, ro_len as u32)?;
    let mut inflater = zlib_rs::Inflate::new(false, 15);
    let dst = core::slice::from_raw_parts_mut(ro_base as *mut u8, ro_len);
    for b in 0..meta.num_blocks {
        let off = b * meta.block_size;
        let len = (ro_len - off).min(meta.block_size);
        if !inflate_one_pure_block(&mut inflater, blob, &meta, b, &mut dst[off..off + len]) {
            return None;
        }
    }
    Some(())
}

#[cfg(target_os = "linux")]
struct LazyPureRegion {
    ro_base: usize,
    map_len: usize,
    meta: PureBlocksMeta,
    blob_ptr: *const u8,
    blob_len: usize,
    memfd: libc::c_int,
    write_view: *mut u8,
    block_ready: Box<[AtomicBool]>,
    lock: AtomicBool,
    inflater: UnsafeCell<zlib_rs::Inflate>,
}

#[cfg(target_os = "linux")]
unsafe impl Sync for LazyPureRegion {}

#[cfg(target_os = "linux")]
const MAX_LAZY_PURE_REGIONS: usize = 32;

#[cfg(target_os = "linux")]
static LAZY_PURE_REGIONS: [AtomicPtr<LazyPureRegion>; MAX_LAZY_PURE_REGIONS] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; MAX_LAZY_PURE_REGIONS];
#[cfg(target_os = "linux")]
static LAZY_PURE_COUNT: AtomicUsize = AtomicUsize::new(0);
#[cfg(target_os = "linux")]
static LAZY_INSTALL_LOCK: Mutex<()> = Mutex::new(());
#[cfg(target_os = "linux")]
static SIGSEGV_INSTALLED: Once = Once::new();
#[cfg(target_os = "linux")]
static mut PREV_SIGSEGV: libc::sigaction = unsafe { core::mem::zeroed() };

#[cfg(target_os = "linux")]
extern "C" fn lazy_pure_sigsegv_handler(
    sig: libc::c_int,
    info: *mut libc::siginfo_t,
    ucontext: *mut libc::c_void,
) {
    if !info.is_null() {
        let addr = unsafe { (*info).si_addr() } as usize;
        let count = LAZY_PURE_COUNT.load(Ordering::Acquire).min(MAX_LAZY_PURE_REGIONS);
        for slot in &LAZY_PURE_REGIONS[..count] {
            let ptr = slot.load(Ordering::Acquire);
            if ptr.is_null() {
                continue;
            }
            let r = unsafe { &*ptr };
            if addr >= r.ro_base && addr < r.ro_base + r.map_len {
                let blk = (addr - r.ro_base) / r.meta.block_size;
                if blk < r.meta.num_blocks {
                    if r.block_ready[blk].load(Ordering::Acquire) {
                        return;
                    }
                    while r
                        .lock
                        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
                        .is_err()
                    {
                        core::hint::spin_loop();
                    }
                    let mut ok = true;
                    if !r.block_ready[blk].load(Ordering::Acquire) {
                        let blk_off = blk * r.meta.block_size;
                        let blob = unsafe { core::slice::from_raw_parts(r.blob_ptr, r.blob_len) };
                        let dst = unsafe {
                            core::slice::from_raw_parts_mut(
                                r.write_view.add(blk_off),
                                r.meta.block_size,
                            )
                        };
                        let inflater = unsafe { &mut *r.inflater.get() };
                        ok = inflate_one_pure_block(inflater, blob, &r.meta, blk, dst);
                        if ok {
                            let mapped = unsafe {
                                libc::mmap(
                                    (r.ro_base + blk_off) as *mut libc::c_void,
                                    r.meta.block_size,
                                    libc::PROT_READ,
                                    libc::MAP_SHARED | libc::MAP_FIXED,
                                    r.memfd,
                                    blk_off as libc::off_t,
                                )
                            };
                            ok = mapped == (r.ro_base + blk_off) as *mut libc::c_void;
                        }
                        if ok {
                            r.block_ready[blk].store(true, Ordering::Release);
                        }
                    }
                    r.lock.store(false, Ordering::Release);
                    if ok {
                        return;
                    }
                }
            }
        }
    }
    // Not one of our lazy literal regions (or corrupt block): chain to previous handler.
    unsafe {
        let prev = core::ptr::addr_of!(PREV_SIGSEGV).read();
        if (prev.sa_flags & libc::SA_SIGINFO) != 0 && prev.sa_sigaction != 0 {
            let f: extern "C" fn(libc::c_int, *mut libc::siginfo_t, *mut libc::c_void) =
                core::mem::transmute(prev.sa_sigaction);
            f(sig, info, ucontext);
            return;
        }
        if prev.sa_sigaction != libc::SIG_DFL && prev.sa_sigaction != libc::SIG_IGN {
            let f: extern "C" fn(libc::c_int) = core::mem::transmute(prev.sa_sigaction);
            f(sig);
            return;
        }
        let mut dfl: libc::sigaction = core::mem::zeroed();
        dfl.sa_sigaction = libc::SIG_DFL;
        libc::sigaction(sig, &dfl, core::ptr::null_mut());
    }
}

#[cfg(target_os = "linux")]
unsafe fn install_lazy_pure_literals(ro_base: usize, ro_len: usize, blob: &[u8]) -> Option<()> {
    let meta = validate_pure_blocks(blob, ro_len as u32)?;
    let page_size = libc::sysconf(libc::_SC_PAGESIZE);
    if page_size <= 0 {
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    let page_size = page_size as usize;
    if !ro_base.is_multiple_of(page_size) || !meta.block_size.is_multiple_of(page_size) {
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    let map_len = ro_len.next_multiple_of(meta.block_size);
    let _guard = LAZY_INSTALL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let slot_idx = LAZY_PURE_COUNT.load(Ordering::Acquire);
    if slot_idx >= MAX_LAZY_PURE_REGIONS {
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    let name = b"beamc_pure_lit\0";
    let fd = libc::syscall(
        libc::SYS_memfd_create,
        name.as_ptr() as *const libc::c_char,
        libc::MFD_CLOEXEC,
    ) as libc::c_int;
    if fd < 0 {
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    if libc::ftruncate(fd, map_len as libc::off_t) != 0 {
        libc::close(fd);
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    let write_view = libc::mmap(
        core::ptr::null_mut(),
        map_len,
        libc::PROT_READ | libc::PROT_WRITE,
        libc::MAP_SHARED,
        fd,
        0,
    );
    if write_view == libc::MAP_FAILED {
        libc::close(fd);
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    let mut sig_ok = true;
    SIGSEGV_INSTALLED.call_once(|| {
        let mut act: libc::sigaction = core::mem::zeroed();
        act.sa_sigaction = lazy_pure_sigsegv_handler as *const () as usize;
        act.sa_flags = libc::SA_SIGINFO;
        libc::sigemptyset(&mut act.sa_mask);
        if libc::sigaction(libc::SIGSEGV, &act, core::ptr::addr_of_mut!(PREV_SIGSEGV)) != 0 {
            sig_ok = false;
        }
    });
    if !sig_ok {
        libc::munmap(write_view, map_len);
        libc::close(fd);
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    let ready: Vec<AtomicBool> = (0..meta.num_blocks).map(|_| AtomicBool::new(false)).collect();
    let region = Box::into_raw(Box::new(LazyPureRegion {
        ro_base,
        map_len,
        meta,
        blob_ptr: blob.as_ptr(),
        blob_len: blob.len(),
        memfd: fd,
        write_view: write_view as *mut u8,
        block_ready: ready.into_boxed_slice(),
        lock: AtomicBool::new(false),
        inflater: UnsafeCell::new(zlib_rs::Inflate::new(false, 15)),
    }));
    LAZY_PURE_REGIONS[slot_idx].store(region, Ordering::Release);
    LAZY_PURE_COUNT.store(slot_idx + 1, Ordering::Release);
    if libc::mprotect(ro_base as *mut libc::c_void, map_len, libc::PROT_NONE) != 0 {
        LAZY_PURE_REGIONS[slot_idx].store(core::ptr::null_mut(), Ordering::Release);
        let _ = Box::from_raw(region);
        libc::munmap(write_view, map_len);
        libc::close(fd);
        return eager_inflate_pure_blocks(ro_base, ro_len, blob);
    }
    Some(())
}

#[cfg(not(target_os = "linux"))]
unsafe fn install_lazy_pure_literals(ro_base: usize, ro_len: usize, blob: &[u8]) -> Option<()> {
    eager_inflate_pure_blocks(ro_base, ro_len, blob)
}

#[cfg(target_os = "linux")]
pub(super) fn discard_packed_pages(encoded: &[u8]) {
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

struct Inflated<'a> {
    compressed: &'a [u8],
    decoder: zlib_rs::Inflate,
    chunk: [u8; INFLATE_CHUNK],
    pos: usize,
    end: usize,
    finished: bool,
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

#[inline(never)]
fn restore_deflate(
    encoded: &[u8],
    words: &mut [u64],
    readonly: u64,
    ro_len: u32,
    storage: u64,
    columns: bool,
) -> Option<()> {
    let input = Inflated {
        compressed: encoded,
        decoder: zlib_rs::Inflate::new(true, 15),
        chunk: [0; INFLATE_CHUNK],
        pos: 0,
        end: 0,
        finished: false,
    };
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
        let start = Barrier::new(4);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    start.wait();
                    unsafe {
                        materialize(
                            &area,
                            PACKED_LITERAL_DEFLATE_TABLE,
                            &materialized,
                            |bytes| {
                                assert_eq!(bytes, stream);
                                discards.fetch_add(1, Ordering::Relaxed);
                            },
                        )
                    }
                    .unwrap();
                });
            }
        });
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

    fn build_pure_blocks(raw: &[u8], block_size: usize) -> Vec<u8> {
        let num_blocks = raw.len().div_ceil(block_size);
        let mut blocks: Vec<(Vec<u8>, bool)> = Vec::with_capacity(num_blocks);
        for chunk in raw.chunks(block_size) {
            let mut out = vec![0u8; zlib_rs::compress_bound(chunk.len()) + 32];
            let mut enc = zlib_rs::Deflate::new(6, false, 15);
            let status = enc
                .compress(chunk, &mut out, zlib_rs::DeflateFlush::Finish)
                .unwrap();
            assert_eq!(status, zlib_rs::Status::StreamEnd);
            out.truncate(enc.total_out() as usize);
            if out.len() < chunk.len() {
                blocks.push((out, false));
            } else {
                blocks.push((chunk.to_vec(), true));
            }
        }
        let mut blob = Vec::new();
        blob.extend_from_slice(&PURE_LITERAL_BLOCKS_MAGIC.to_le_bytes());
        blob.extend_from_slice(&(block_size as u32).to_le_bytes());
        blob.extend_from_slice(&(num_blocks as u32).to_le_bytes());
        blob.extend_from_slice(&(raw.len() as u32).to_le_bytes());
        let mut cur = 0u32;
        for (b, is_raw) in &blocks {
            let entry = cur | if *is_raw { PURE_LITERAL_BLOCK_RAW_FLAG } else { 0 };
            blob.extend_from_slice(&entry.to_le_bytes());
            cur += b.len() as u32;
        }
        blob.extend_from_slice(&cur.to_le_bytes());
        for (b, _) in blocks {
            blob.extend_from_slice(&b);
        }
        blob
    }

    #[test]
    fn lazy_pure_blocks_rejects_corrupted_header_and_directory() {
        let raw = vec![0xABu8; 4096 * 2 + 128];
        let valid = build_pure_blocks(&raw, 4096);
        assert!(validate_pure_blocks(&valid, raw.len() as u32).is_some());

        // Bad magic
        let mut bad_magic = valid.clone();
        bad_magic[0] ^= 0xFF;
        assert!(validate_pure_blocks(&bad_magic, raw.len() as u32).is_none());

        // Wrong expected raw_len
        assert!(validate_pure_blocks(&valid, (raw.len() + 8) as u32).is_none());

        // Truncated directory / payload
        assert!(validate_pure_blocks(&valid[..12], raw.len() as u32).is_none());
        assert!(validate_pure_blocks(&valid[..valid.len() - 1], raw.len() as u32).is_none());

        // Out-of-order offset
        let mut bad_off = valid.clone();
        bad_off[20..24].copy_from_slice(&0x00FF_FFFFu32.to_le_bytes());
        assert!(validate_pure_blocks(&bad_off, raw.len() as u32).is_none());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn lazy_pure_blocks_roundtrip_cross_boundary_and_concurrent_first_access() {
        use std::sync::{Arc, Barrier};
        // 3 blocks of 32 KiB + partial 4096-byte tail:
        // block 0: compressible pattern, block 1: incompressible pseudo-random (raw),
        // block 2: compressible pattern, block 3: partial tail.
        let bsz = 32 * 1024;
        let raw_len = bsz * 3 + 4096;
        let mut raw = vec![0u8; raw_len];
        for (i, b) in raw.iter_mut().enumerate().take(bsz) {
            *b = ((i / 16) % 251) as u8;
        }
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        for b in &mut raw[bsz..bsz * 2] {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *b = x as u8;
        }
        for (i, b) in raw[bsz * 2..].iter_mut().enumerate() {
            *b = ((i / 8) % 199) as u8;
        }
        let blob: &'static [u8] = Box::leak(build_pure_blocks(&raw, bsz).into_boxed_slice());
        let map_len = raw_len.next_multiple_of(bsz);
        let base = unsafe {
            libc::mmap(
                core::ptr::null_mut(),
                map_len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        assert_ne!(base, libc::MAP_FAILED);
        let ro_base = base as usize;
        unsafe { install_lazy_pure_literals(ro_base, raw_len, blob) }.expect("install lazy pure");

        // Verify cross-block boundary read between block 0 (compressed) and block 1 (raw).
        let view = unsafe { core::slice::from_raw_parts(ro_base as *const u8, raw_len) };
        assert_eq!(&view[bsz - 16..bsz + 16], &raw[bsz - 16..bsz + 16]);

        // 8 threads simultaneously fault block 2 and partial block 3 at the exact same instant.
        let expected = Arc::new(raw);
        let barrier = Arc::new(Barrier::new(8));
        let mut handles = Vec::new();
        for _ in 0..8 {
            let exp = Arc::clone(&expected);
            let bar = Arc::clone(&barrier);
            handles.push(std::thread::spawn(move || {
                bar.wait();
                let s = unsafe { core::slice::from_raw_parts(ro_base as *const u8, raw_len) };
                assert_eq!(&s[bsz * 2..], &exp[bsz * 2..]);
                assert_eq!(&s[..bsz * 2], &exp[..bsz * 2]);
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
    }
}
