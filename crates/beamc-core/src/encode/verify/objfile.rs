//! Minimal, bounded reader of the relocatable objects the driver writes (ELF64 and Mach-O
//! 64-bit), for `verify_object_tables` (V1.7d): find a defined symbol and the bytes of the
//! section that holds it, as the linker will see them. Fail-closed: any out-of-range offset,
//! count or index is `None`. Every loop is bounded by a header count checked against the input.

use alloc::string::String;
use alloc::vec::Vec;

fn rd16(b: &[u8], at: usize) -> Option<usize> {
    if at < b.len() && at + 2 <= b.len() {
        Some(usize::from(b[at]) | (usize::from(b[at + 1]) << 8))
    } else {
        None
    }
}

fn rd32(b: &[u8], at: usize) -> Option<usize> {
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

fn rd64(b: &[u8], at: usize) -> Option<usize> {
    let lo = rd32(b, at)?;
    let hi = rd32(b, at + 4)?;
    if hi != 0 {
        return None;
    }
    Some(lo)
}

/// The NUL-terminated string at `at` equals `name` (bounded by `end`).
fn name_is(b: &[u8], at: usize, end: usize, name: &[u8]) -> bool {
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

// ---- Data view of an ELF64 object (`LIT-SYMS-POST-GLUE`) -----------------------------------

/// The section indices of an ELF64 object `data_view` reads (`shnum` when absent).
struct ElfSecs {
    text: usize,
    rodata: usize,
    relro: usize,
    rela_text: usize,
    rela_relro: usize,
    bss: usize,
    symtab: usize,
}

/// The section header table of an ELF64 little-endian object: `(shoff, shnum, shstrndx)`.
fn elf_header(obj: &[u8]) -> Option<(usize, usize, usize)> {
    if obj.len() < 64 || obj[0] != 0x7f || obj[1] != b'E' || obj[2] != b'L' || obj[3] != b'F' {
        return None;
    }
    if obj[4] != 2 || obj[5] != 1 {
        return None;
    }
    let shoff = rd64(obj, 0x28)?;
    let shentsize = rd16(obj, 0x3a)?;
    let shnum = rd16(obj, 0x3c)?;
    let shstrndx = rd16(obj, 0x3e)?;
    if shentsize != 64 || shnum == 0 || shstrndx >= shnum || shoff > obj.len() || shnum * 64 > obj.len() - shoff {
        return None;
    }
    Some((shoff, shnum, shstrndx))
}

/// `(file offset, size)` of section `i`, inside the object.
fn elf_range(obj: &[u8], shoff: usize, i: usize) -> Option<(usize, usize)> {
    let s = shoff + i * 64;
    let off = rd64(obj, s + 0x18)?;
    let size = rd64(obj, s + 0x20)?;
    if off > obj.len() || size > obj.len() - off {
        return None;
    }
    Some((off, size))
}

/// Record section `i` as `slot` when its name matches; a second section of the same name is
/// a duplicate (`false`).
fn elf_name_slot(obj: &[u8], at: usize, end: usize, name: &[u8], i: usize, slot: &mut usize, shnum: usize) -> bool {
    if name_is(obj, at, end, name) {
        if *slot != shnum {
            return false;
        }
        *slot = i;
    }
    true
}

/// Find the sections by name (each at most once); the symbol table is required.
fn elf_sections(obj: &[u8], shoff: usize, shnum: usize, shstrndx: usize) -> Option<ElfSecs> {
    let (str_off, str_size) = elf_range(obj, shoff, shstrndx)?;
    let str_end = str_off + str_size;
    let mut s = ElfSecs {
        text: shnum,
        rodata: shnum,
        relro: shnum,
        rela_text: shnum,
        rela_relro: shnum,
        bss: shnum,
        symtab: shnum,
    };
    let mut ok = true;
    let mut i = 1;
    while i < shnum && ok {
        match rd32(obj, shoff + i * 64) {
            Some(n) => {
                let at = str_off + n;
                ok = elf_name_slot(obj, at, str_end, b".text", i, &mut s.text, shnum)
                    && elf_name_slot(obj, at, str_end, b".rodata", i, &mut s.rodata, shnum)
                    && elf_name_slot(obj, at, str_end, b".data.rel.ro", i, &mut s.relro, shnum)
                    && elf_name_slot(obj, at, str_end, b".rela.text", i, &mut s.rela_text, shnum)
                    && elf_name_slot(obj, at, str_end, b".rela.data.rel.ro", i, &mut s.rela_relro, shnum)
                    && elf_name_slot(obj, at, str_end, b".bss.beamc_literals", i, &mut s.bss, shnum)
                    && elf_name_slot(obj, at, str_end, b".symtab", i, &mut s.symtab, shnum);
                let ty = rd32(obj, shoff + i * 64 + 4);
                if ty == Some(2) && s.symtab != i {
                    // A symbol table under another name.
                    ok = false;
                }
                if (ty == Some(4) || ty == Some(9)) && s.rela_text != i && s.rela_relro != i {
                    // A relocation section the view does not read (another `SHT_RELA`, or any
                    // `SHT_REL`): the linker would apply it, so the object is refused.
                    ok = false;
                }
            }
            None => ok = false,
        }
        i += 1;
    }
    if ok && s.symtab != shnum && rela_applies_to(obj, shoff, s.rela_text, s.text, shnum) && rela_applies_to(obj, shoff, s.rela_relro, s.relro, shnum) {
        Some(s)
    } else {
        None
    }
}

/// The relocation section `rela` (`shnum`: absent) is an `SHT_RELA` whose `sh_info` is section
/// `target`, the section the view reads its relocations for.
fn rela_applies_to(obj: &[u8], shoff: usize, rela: usize, target: usize, shnum: usize) -> bool {
    if rela == shnum {
        true
    } else {
        rd32(obj, shoff + rela * 64 + 4) == Some(4) && target != shnum && rd32(obj, shoff + rela * 64 + 44) == Some(target)
    }
}

/// The file bytes of section `i` (`shnum`: absent, empty). `SHT_NOBITS` and `SHF_COMPRESSED`
/// sections have no bytes the linker places.
fn elf_bytes(obj: &[u8], shoff: usize, shnum: usize, i: usize) -> Option<Vec<u8>> {
    if i == shnum {
        return Some(Vec::new());
    }
    let s = shoff + i * 64;
    let ty = rd32(obj, s + 4)?;
    let flags = rd64(obj, s + 8)?;
    if ty == 8 || flags & 0x800 != 0 || !placed_flags_ok(flags) {
        return None;
    }
    let (off, size) = elf_range(obj, shoff, i)?;
    Some(obj[off..off + size].to_vec())
}

/// Section flags `flags` of a section the linker places as one piece at its own address: allocated
/// (`SHF_ALLOC`), and not mergeable (`SHF_MERGE`, which lets the linker split and deduplicate it),
/// not in a group (`SHF_GROUP`, which a linker may discard as a COMDAT duplicate) and not excluded
/// (`SHF_EXCLUDE`). `TCB-LINK`'s `LINK-DATA` (b) rests on this check.
fn placed_flags_ok(flags: usize) -> bool {
    (flags & 0x2 != 0) && (flags & 0x10 == 0) && (flags & 0x200 == 0) && (flags & 0x8000_0000 == 0)
}

/// The NUL-terminated UTF-8 name at `at` (bounded by `end`). An explicit `match` (not
/// `Result::ok`) keeps the function inside the Aeneas subset's known shapes.
#[allow(clippy::manual_ok_err)]
fn elf_name(obj: &[u8], at: usize, end: usize) -> Option<String> {
    if at >= end || end > obj.len() {
        return None;
    }
    let mut k = at;
    let mut found = false;
    while k < end && !found {
        if obj[k] == 0 {
            found = true;
        } else {
            k += 1;
        }
    }
    if !found {
        return None;
    }
    match String::from_utf8(obj[at..k].to_vec()) {
        Ok(s) => Some(s),
        Err(_) => None,
    }
}

/// The section a symbol defined in section `shndx` belongs to, if `data_view` keeps it.
fn elf_sym_section(s: &ElfSecs, shndx: usize) -> Option<crate::encode::SymSection> {
    if shndx == s.text {
        Some(crate::encode::SymSection::Text)
    } else if shndx == s.rodata {
        Some(crate::encode::SymSection::Rodata)
    } else if shndx == s.relro {
        Some(crate::encode::SymSection::Relro)
    } else if shndx == s.bss {
        Some(crate::encode::SymSection::Bss)
    } else {
        None
    }
}

/// The symbol table: every symbol's name (index order) and the defined symbols of the kept
/// sections.
struct ElfSyms {
    names: Vec<String>,
    /// Symbol `i` is one of `defined`.
    kept: Vec<bool>,
    defined: Vec<crate::encode::DefinedSymbol>,
}

fn elf_symbols(obj: &[u8], shoff: usize, shnum: usize, s: &ElfSecs) -> Option<ElfSyms> {
    let sh = shoff + s.symtab * 64;
    let link = rd32(obj, sh + 0x28)?;
    if link == 0 || link >= shnum {
        return None;
    }
    let (sym_off, sym_size) = elf_range(obj, shoff, s.symtab)?;
    let (str_off, str_size) = elf_range(obj, shoff, link)?;
    if sym_size % 24 != 0 {
        return None;
    }
    let count = sym_size / 24;
    let mut out = ElfSyms { names: Vec::with_capacity(count), kept: Vec::with_capacity(count), defined: Vec::new() };
    let mut ok = true;
    let mut k = 0;
    while k < count && ok {
        ok = elf_symbol(obj, sym_off + k * 24, str_off, str_off + str_size, s, &mut out);
        k += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

/// Read the symbol at `e` into `out`.
fn elf_symbol(obj: &[u8], e: usize, str_off: usize, str_end: usize, s: &ElfSecs, out: &mut ElfSyms) -> bool {
    let (n, shndx, value, size) = match (rd32(obj, e), rd16(obj, e + 6), rd64(obj, e + 8), rd64(obj, e + 16)) {
        (Some(a), Some(b), Some(c), Some(d)) => (a, b, c, d),
        _ => return false,
    };
    let name = if n == 0 {
        String::new()
    } else {
        match elf_name(obj, str_off + n, str_end) {
            Some(x) => x,
            None => return false,
        }
    };
    // Binding (high nibble of `st_info`): only STB_LOCAL (0) and STB_GLOBAL (1) are read; a weak
    // or GNU-unique symbol could be overridden or merged by another link input, so it is refused
    // rather than read as local.
    if obj[e + 4] >> 4 > 1 {
        return false;
    }
    let mut kept = false;
    if n != 0 && shndx != 0 {
        if let Some(section) = elf_sym_section(s, shndx) {
            if value > 0xffff_ffff || size > 0xffff_ffff {
                return false;
            }
            kept = true;
            out.defined.push(crate::encode::DefinedSymbol {
                name: name.clone(),
                section,
                offset: value as u32,
                size: size as u32,
                global: obj[e + 4] >> 4 == 1,
                is_func: obj[e + 4] & 0xf == 2,
            });
        }
    }
    out.names.push(name);
    out.kept.push(kept);
    true
}

/// The relocation kind of ELF type `ty` for `machine`.
fn elf_reloc_kind(machine: usize, ty: usize) -> Option<crate::encode::RelocKind> {
    use crate::encode::RelocKind;
    if machine == 62 {
        if ty == 1 {
            Some(RelocKind::Abs64)
        } else if ty == 2 {
            Some(RelocKind::X86Pc32)
        } else if ty == 4 {
            Some(RelocKind::X86PcRel32)
        } else {
            None
        }
    } else if machine == 183 {
        if ty == 257 {
            Some(RelocKind::Abs64)
        } else if ty == 283 {
            Some(RelocKind::AArch64Call26)
        } else if ty == 275 {
            Some(RelocKind::AArch64AdrpPage21)
        } else if ty == 277 {
            Some(RelocKind::AArch64AddLo12)
        } else {
            None
        }
    } else {
        None
    }
}

/// The relocations of `.rela` section `i` (`shnum`: none), which must apply to section
/// `target`. With `distinct`, one relocation per referenced symbol (the first).
fn elf_relocs(
    obj: &[u8],
    shoff: usize,
    shnum: usize,
    i: usize,
    target: usize,
    machine: usize,
    syms: &ElfSyms,
    distinct: bool,
    outside: &mut Vec<String>,
) -> Option<Vec<crate::encode::Relocation>> {
    let mut out = Vec::new();
    if i == shnum {
        return Some(out);
    }
    let sh = shoff + i * 64;
    if rd32(obj, sh + 4) != Some(4) || rd32(obj, sh + 0x2c) != Some(target) || target == shnum {
        return None;
    }
    let (off, size) = elf_range(obj, shoff, i)?;
    if size % 24 != 0 {
        return None;
    }
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(syms.names.len(), false);
    let mut ok = true;
    let mut k = 0;
    while k < size / 24 && ok {
        ok = elf_reloc(obj, off + k * 24, machine, syms, distinct, &mut seen, &mut out, outside);
        k += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

/// Read the relocation at `e` into `out`.
fn elf_reloc(
    obj: &[u8],
    e: usize,
    machine: usize,
    syms: &ElfSyms,
    distinct: bool,
    seen: &mut [bool],
    out: &mut Vec<crate::encode::Relocation>,
    outside: &mut Vec<String>,
) -> bool {
    let (r_off, ty, sym, lo, hi) = match (rd64(obj, e), rd32(obj, e + 8), rd32(obj, e + 12), rd32(obj, e + 16), rd32(obj, e + 20)) {
        (Some(a), Some(b), Some(c), Some(d), Some(f)) => (a, b, c, d, f),
        _ => return false,
    };
    let kind = match elf_reloc_kind(machine, ty) {
        Some(k) => k,
        None => return false,
    };
    if sym == 0 || sym >= syms.names.len() || r_off > 0xffff_ffff {
        return false;
    }
    if distinct && seen[sym] {
        return true;
    }
    if !seen[sym] && !syms.kept[sym] {
        outside.push(syms.names[sym].clone());
    }
    seen[sym] = true;
    let addend = ((hi as u64) << 32 | lo as u64) as i64;
    out.push(crate::encode::Relocation { offset: r_off as u32, symbol: syms.names[sym].clone(), kind, addend });
    true
}

/// What `data_view` reads from an object.
pub struct ObjView {
    /// The placed data, as a `CompiledProgram`.
    pub data: crate::encode::CompiledProgram,
    /// The names of the symbols a relocation (of `.text` or `.data.rel.ro`) references that
    /// are not defined in a kept section of the object (undefined, absolute, or elsewhere):
    /// the linker may resolve them to another object's definition.
    pub outside: Vec<String>,
}

/// The size of the literal storage section `i` (`SHT_NOBITS`; `shnum`: absent, 0).
fn elf_bss_size(obj: &[u8], shoff: usize, shnum: usize, i: usize) -> Option<usize> {
    if i == shnum {
        return Some(0);
    }
    let sh = shoff + i * 64;
    if rd32(obj, sh + 4) != Some(8) || !placed_flags_ok(rd64(obj, sh + 8)?) {
        return None;
    }
    let size = rd64(obj, sh + 0x20)?;
    if size > 0xffff_ffff {
        return None;
    }
    Some(size)
}

/// The target of ELF machine `machine` (x86-64, AArch64).
fn elf_target(machine: usize) -> Option<crate::Target> {
    if machine == 62 {
        Some(crate::Target::LinuxX86_64)
    } else if machine == 183 {
        Some(crate::Target::LinuxAArch64)
    } else {
        None
    }
}

/// The data an ELF64 relocatable object places, as a `CompiledProgram` (`LIT-SYMS-POST-GLUE`):
/// `.rodata`, `.data.rel.ro` and its relocations, the size of `.bss.beamc_literals`, every
/// defined symbol (local or global) of `.text` / `.rodata` / `.data.rel.ro` /
/// `.bss.beamc_literals` at its `st_value`, and in `relocs` one relocation per symbol `.text`
/// references (`.rela.text`, first occurrence). Other fields are empty. `None` for anything
/// else than a well-formed ELF64 little-endian object (Mach-O included): the caller rejects.
pub fn data_view(obj: &[u8]) -> Option<ObjView> {
    let (shoff, shnum, shstrndx) = elf_header(obj)?;
    // A relocatable object (`ET_REL`): the linker places its sections.
    if rd16(obj, 0x10)? != 1 {
        return None;
    }
    let machine = rd16(obj, 0x12)?;
    let target = elf_target(machine)?;
    let s = elf_sections(obj, shoff, shnum, shstrndx)?;
    if s.text != shnum && !placed_flags_ok(rd64(obj, shoff + s.text * 64 + 8)?) {
        return None;
    }
    let rodata = elf_bytes(obj, shoff, shnum, s.rodata)?;
    let relro = elf_bytes(obj, shoff, shnum, s.relro)?;
    let bss_size = elf_bss_size(obj, shoff, shnum, s.bss)?;
    let syms = elf_symbols(obj, shoff, shnum, &s)?;
    let mut outside = Vec::new();
    let relocs = elf_relocs(obj, shoff, shnum, s.rela_text, s.text, machine, &syms, true, &mut outside)?;
    let relro_relocs = elf_relocs(obj, shoff, shnum, s.rela_relro, s.relro, machine, &syms, false, &mut outside)?;
    let data = crate::encode::CompiledProgram {
        target,
        atom_table: Vec::new(),
        text: Vec::new(),
        relocs,
        funcs: Vec::new(),
        rodata,
        relro,
        literal_bss_size: bss_size as u32,
        relro_relocs,
        symbols: syms.defined,
        stack_maps: Vec::new(),
        pcln: Vec::new(),
        reflection_atoms: Vec::new(),
        reds_sites: Vec::new(),
        step_addrs: Vec::new(),
        safepoint_rets: Vec::new(),
    };
    Some(ObjView { data, outside })
}
