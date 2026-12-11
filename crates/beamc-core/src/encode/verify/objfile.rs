//! Minimal, bounded reader of the relocatable objects the driver writes (ELF64 and Mach-O
//! 64-bit), for `verify_object_tables` (V1.7d): find a defined symbol and the bytes of the
//! section that holds it, as the linker will see them. Fail-closed: any out-of-range offset,
//! count or index is `None`. Every loop is bounded by a header count checked against the input.

use alloc::vec::Vec;

pub(super) fn rd16(b: &[u8], at: usize) -> Option<usize> {
    if at < b.len() && at + 2 <= b.len() {
        Some(usize::from(b[at]) | (usize::from(b[at + 1]) << 8))
    } else {
        None
    }
}

pub(super) fn rd32(b: &[u8], at: usize) -> Option<usize> {
    if at < b.len() && at + 4 <= b.len() {
        Some(
            usize::from(b[at])
                | (usize::from(b[at + 1]) << 8)
                | (usize::from(b[at + 2]) << 16)
                | (usize::from(b[at + 3]) << 24),
        )
    } else {
        None
    }
}

pub(super) fn rd64(b: &[u8], at: usize) -> Option<usize> {
    let lo = rd32(b, at)?;
    let hi = rd32(b, at + 4)?;
    if hi != 0 {
        return None;
    }
    Some(lo)
}

/// The NUL-terminated string at `at` equals `name` (bounded by `end`).
pub(super) fn name_is(b: &[u8], at: usize, end: usize, name: &[u8]) -> bool {
    if at > end || end > b.len() || name.len() >= end - at {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while i < name.len() && ok {
        ok = b[at + i] == name[i];
        i += 1;
    }
    ok && b[at + name.len()] == 0
}

/// A symbol found in an object: the bytes of its section and its offset in them.
pub struct Located {
    pub section: Vec<u8>,
    pub offset: usize,
}

/// The result of looking a symbol up. `Malformed` is anything other than "the object is
/// well-formed and has no global definition of the name": a header or table out of range, more
/// than one definition, a non-global definition, a definition in a section with no file bytes
/// or with compressed contents. The checker fails on it.
pub enum Find {
    Absent,
    Found(Located),
    Malformed,
}

/// Find the unique global defined symbol `name` in an ELF64 or Mach-O 64-bit relocatable
/// object.
pub fn locate(obj: &[u8], name: &str) -> Find {
    if obj.len() >= 4 && obj[0] == 0x7f && obj[1] == b'E' && obj[2] == b'L' && obj[3] == b'F' {
        elf_locate(obj, name.as_bytes())
    } else if rd32(obj, 0) == Some(0xfeed_facf) {
        macho_locate(obj, name.as_bytes())
    } else {
        Find::Malformed
    }
}

/// `Located` from a section `(file offset, size)` and an offset in it, bounds-checked.
fn located(obj: &[u8], off: usize, size: usize, value: usize) -> Find {
    match off.checked_add(size) {
        Some(end) => {
            if end <= obj.len() && value <= size {
                Find::Found(Located { section: obj[off..end].to_vec(), offset: value })
            } else {
                Find::Malformed
            }
        }
        None => Find::Malformed,
    }
}

/// ELF symbol scan state: matches of `name` (global defined ones, and any other).
struct ElfHits {
    globals: usize,
    others: usize,
    shndx: usize,
    value: usize,
}

fn elf_locate(obj: &[u8], name: &[u8]) -> Find {
    if obj.len() < 64 || obj[4] != 2 || obj[5] != 1 {
        return Find::Malformed;
    }
    let (shoff, shentsize, shnum) = match (rd64(obj, 0x28), rd16(obj, 0x3a), rd16(obj, 0x3c)) {
        (Some(a), Some(b), Some(c)) => (a, b, c),
        _ => return Find::Malformed,
    };
    if shentsize != 64 || shoff + shnum * 64 > obj.len() {
        return Find::Malformed;
    }
    // The symbol table (exactly one) and its string table.
    let mut symtab = shnum;
    let mut symtabs = 0;
    let mut i = 0;
    while i < shnum {
        if rd32(obj, shoff + i * 64 + 4) == Some(2) {
            symtab = i;
            symtabs += 1;
        }
        i += 1;
    }
    if symtabs != 1 {
        return Find::Malformed;
    }
    let sh = shoff + symtab * 64;
    let (sym_off, sym_size, link) = match (rd64(obj, sh + 0x18), rd64(obj, sh + 0x20), rd32(obj, sh + 0x28)) {
        (Some(a), Some(b), Some(c)) => (a, b, c),
        _ => return Find::Malformed,
    };
    if link >= shnum || sym_off + sym_size > obj.len() || sym_size % 24 != 0 {
        return Find::Malformed;
    }
    let strh = shoff + link * 64;
    let (str_off, str_size) = match (rd64(obj, strh + 0x18), rd64(obj, strh + 0x20)) {
        (Some(a), Some(b)) => (a, b),
        _ => return Find::Malformed,
    };
    let str_end = str_off + str_size;
    if str_end > obj.len() {
        return Find::Malformed;
    }
    let count = sym_size / 24;
    let mut hits = ElfHits { globals: 0, others: 0, shndx: 0, value: 0 };
    let mut ok = true;
    let mut k = 0;
    while k < count && ok {
        let s = sym_off + k * 24;
        match (rd32(obj, s), rd16(obj, s + 6), rd64(obj, s + 8)) {
            (Some(n), Some(shndx), Some(value)) => {
                if str_off + n < str_end && name_is(obj, str_off + n, str_end, name) {
                    // st_info: binding in the high nibble (STB_GLOBAL = 1); defined in a real
                    // section (not SHN_UNDEF, not SHN_LORESERVE.. such as SHN_ABS / SHN_COMMON).
                    let global = if obj[s + 4] >> 4 == 1 { true } else { false };
                    if global && shndx != 0 && shndx < 0xff00 && shndx < shnum {
                        hits.globals += 1;
                        hits.shndx = shndx;
                        hits.value = value;
                    } else {
                        hits.others += 1;
                    }
                }
            }
            _ => ok = false,
        }
        k += 1;
    }
    if !ok {
        return Find::Malformed;
    }
    if hits.globals == 0 && hits.others == 0 {
        return Find::Absent;
    }
    if hits.globals != 1 || hits.others != 0 {
        return Find::Malformed;
    }
    let s = shoff + hits.shndx * 64;
    // SHT_NOBITS has no bytes in the file; SHF_COMPRESSED (0x800) contents are not the bytes
    // the linker places.
    match (rd32(obj, s + 4), rd64(obj, s + 8), rd64(obj, s + 0x18), rd64(obj, s + 0x20)) {
        (Some(ty), Some(flags), Some(off), Some(size)) => {
            if ty == 8 || flags & 0x800 != 0 {
                Find::Malformed
            } else {
                located(obj, off, size, hits.value)
            }
        }
        _ => Find::Malformed,
    }
}

/// A Mach-O section: address, size, file offset and the section type (`flags & 0xff`).
struct MachSection {
    addr: usize,
    size: usize,
    off: usize,
    kind: usize,
}

fn macho_locate(obj: &[u8], name: &[u8]) -> Find {
    let (ncmds, sizeofcmds) = match (rd32(obj, 16), rd32(obj, 20)) {
        (Some(a), Some(b)) => (a, b),
        _ => return Find::Malformed,
    };
    if 32 + sizeofcmds > obj.len() {
        return Find::Malformed;
    }
    // Sections in ordinal order.
    let mut sections: Vec<MachSection> = Vec::new();
    let mut symtab: Option<(usize, usize, usize, usize)> = None;
    let mut at = 32;
    let mut ok = true;
    let mut c = 0;
    while c < ncmds && ok {
        match (rd32(obj, at), rd32(obj, at + 4)) {
            (Some(cmd), Some(size)) => {
                if size < 8 || at + size > 32 + sizeofcmds {
                    ok = false;
                } else {
                    if cmd == 0x19 {
                        ok = macho_sections(obj, at, size, &mut sections);
                    } else if cmd == 0x2 {
                        match (rd32(obj, at + 8), rd32(obj, at + 12), rd32(obj, at + 16), rd32(obj, at + 20)) {
                            (Some(a), Some(b), Some(d), Some(e)) => {
                                if symtab.is_some() {
                                    ok = false;
                                }
                                symtab = Some((a, b, d, e));
                            }
                            _ => ok = false,
                        }
                    }
                    at += size;
                }
            }
            _ => ok = false,
        }
        c += 1;
    }
    let (symoff, nsyms, stroff, strsize) = match symtab {
        Some(t) => t,
        None => return Find::Malformed,
    };
    let str_end = stroff + strsize;
    if !ok || symoff + nsyms * 16 > obj.len() || str_end > obj.len() {
        return Find::Malformed;
    }
    // Mach-O C symbols carry a leading underscore.
    let mut want: Vec<u8> = Vec::with_capacity(name.len() + 1);
    want.push(b'_');
    want.extend_from_slice(name);
    let mut globals = 0;
    let mut others = 0;
    let mut sect = 0;
    let mut value = 0;
    let mut k = 0;
    while k < nsyms && ok {
        let s = symoff + k * 16;
        match (rd32(obj, s), rd64(obj, s + 8)) {
            (Some(n), Some(v)) => {
                if stroff + n < str_end && name_is(obj, stroff + n, str_end, &want) {
                    let ty = obj[s + 4];
                    // Not a debugging (N_STAB) entry, N_SECT, and external (N_EXT).
                    if ty & 0xe0 == 0 && ty & 0x0e == 0x0e && ty & 0x01 == 0x01 && obj[s + 5] != 0 {
                        globals += 1;
                        sect = usize::from(obj[s + 5]);
                        value = v;
                    } else {
                        others += 1;
                    }
                }
            }
            _ => ok = false,
        }
        k += 1;
    }
    if !ok {
        return Find::Malformed;
    }
    if globals == 0 && others == 0 {
        return Find::Absent;
    }
    if globals != 1 || others != 0 || sect > sections.len() {
        return Find::Malformed;
    }
    let m = &sections[sect - 1];
    // Zero-fill section types (S_ZEROFILL, S_GB_ZEROFILL, S_THREAD_LOCAL_ZEROFILL) have no
    // file bytes.
    if m.kind == 0x1 || m.kind == 0xc || m.kind == 0x12 || value < m.addr {
        return Find::Malformed;
    }
    located(obj, m.off, m.size, value - m.addr)
}

/// Append the sections of an `LC_SEGMENT_64` command at `at` (`size` bytes).
fn macho_sections(obj: &[u8], at: usize, size: usize, sections: &mut Vec<MachSection>) -> bool {
    let nsects = match rd32(obj, at + 64) {
        Some(n) => n,
        None => return false,
    };
    if 72 + nsects * 80 > size {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while i < nsects && ok {
        let s = at + 72 + i * 80;
        match (rd64(obj, s + 32), rd64(obj, s + 40), rd32(obj, s + 48), rd32(obj, s + 64)) {
            (Some(addr), Some(size), Some(off), Some(flags)) => {
                sections.push(MachSection { addr, size, off, kind: flags & 0xff })
            }
            _ => ok = false,
        }
        i += 1;
    }
    ok
}
