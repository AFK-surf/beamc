//! Inspect `--link-extra` native objects and static archives to determine
//! whether any external code references `beamc_cabi__*` C-ABI entry wrappers.
//!
//! Standard static NIFs only reference `enif_*` and `beamrt_*` symbols, so a
//! standalone executable linked with static NIFs does not need C-ABI wrappers
//! emitted for every exported BEAM function. Any unrecognized, unreadable, or
//! malformed input safely fails open (`true`) so C harnesses never break.

use std::path::PathBuf;

const CABI_PREFIX: &[u8] = b"beamc_cabi__";
const CABI_PREFIX_DARWIN: &[u8] = b"_beamc_cabi__";

const AR_MAGIC: &[u8; 8] = b"!<arch>\n";
const AR_HDR_LEN: usize = 60;
const ELF_MAGIC: &[u8; 4] = b"\x7fELF";

const MH_MAGIC_64: u32 = 0xFEED_FACF;
const FAT_MAGIC_BE: u32 = 0xCAFE_BABE;
const FAT_MAGIC_64_BE: u32 = 0xCAFE_BABF;

const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_DYNSYM: u32 = 11;
const SHN_UNDEF: u16 = 0;

const LC_SYMTAB: u32 = 0x02;
const N_STAB: u8 = 0xE0;
const N_TYPE: u8 = 0x0E;
const N_UNDF: u8 = 0x00;

/// Returns `true` if any `--link-extra` input references an undefined
/// `beamc_cabi__*` (or Darwin `_beamc_cabi__*`) symbol, or if any input
/// cannot be read or cleanly parsed as an ELF64, Mach-O 64, fat binary, or
/// POSIX/GNU/BSD `ar` archive.
pub fn link_extra_needs_cabi_wrappers(extra: &[PathBuf]) -> bool {
    for path in extra {
        let Ok(bytes) = std::fs::read(path) else {
            return true;
        };
        if bytes_need_cabi_wrappers(&bytes) {
            return true;
        }
    }
    false
}

/// Pure-buffer entry point (used by tests and `link_extra_needs_cabi_wrappers`).
/// Returns `true` if `data` references `beamc_cabi__*` or cannot be cleanly parsed.
pub(crate) fn bytes_need_cabi_wrappers(data: &[u8]) -> bool {
    // Iterative worklist avoids recursion on nested fat/archive containers.
    let mut stack: Vec<&[u8]> = vec![data];
    let mut seen_container_steps: usize = 0;
    const MAX_WORKLIST_ITEMS: usize = 65_536;

    while let Some(buf) = stack.pop() {
        seen_container_steps += 1;
        if seen_container_steps > MAX_WORKLIST_ITEMS {
            return true;
        }
        if buf.starts_with(AR_MAGIC) {
            if !push_archive_members(buf, &mut stack) {
                return true;
            }
            continue;
        }
        if buf.len() >= 4 {
            let be_magic = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]);
            if be_magic == FAT_MAGIC_BE || be_magic == FAT_MAGIC_64_BE {
                if !push_macho_fat_slices(buf, be_magic == FAT_MAGIC_64_BE, &mut stack) {
                    return true;
                }
                continue;
            }
        }
        if buf.starts_with(ELF_MAGIC) {
            match scan_elf64_le(buf) {
                Some(true) | None => return true,
                Some(false) => continue,
            }
        }
        if buf.len() >= 4
            && u32::from_le_bytes([buf[0], buf[1], buf[2], buf[3]]) == MH_MAGIC_64
        {
            match scan_macho64_le(buf) {
                Some(true) | None => return true,
                Some(false) => continue,
            }
        }
        // Unrecognized format (e.g. C source, linker script, thin archive, bitcode): fail open.
        return true;
    }
    false
}

fn is_cabi_symbol(name: &[u8]) -> bool {
    name.starts_with(CABI_PREFIX) || name.starts_with(CABI_PREFIX_DARWIN)
}

fn cstr_at(strtab: &[u8], off: usize) -> Option<&[u8]> {
    let tail = strtab.get(off..)?;
    let nul = tail.iter().position(|&b| b == 0)?;
    Some(&tail[..nul])
}

fn read_u16_le(b: &[u8], off: usize) -> Option<u16> {
    let s: [u8; 2] = b.get(off..off + 2)?.try_into().ok()?;
    Some(u16::from_le_bytes(s))
}

fn read_u32_le(b: &[u8], off: usize) -> Option<u32> {
    let s: [u8; 4] = b.get(off..off + 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(s))
}

fn read_u64_le(b: &[u8], off: usize) -> Option<u64> {
    let s: [u8; 8] = b.get(off..off + 8)?.try_into().ok()?;
    Some(u64::from_le_bytes(s))
}

fn read_u32_be(b: &[u8], off: usize) -> Option<u32> {
    let s: [u8; 4] = b.get(off..off + 4)?.try_into().ok()?;
    Some(u32::from_be_bytes(s))
}

fn read_u64_be(b: &[u8], off: usize) -> Option<u64> {
    let s: [u8; 8] = b.get(off..off + 8)?.try_into().ok()?;
    Some(u64::from_be_bytes(s))
}

/// Scans an ELF64 little-endian object/shared library for undefined `beamc_cabi__*` symbols.
/// Returns `None` on malformed/unsupported ELF so the caller fails open.
fn scan_elf64_le(buf: &[u8]) -> Option<bool> {
    // ELF64 header is 64 bytes: EI_CLASS=2 (64-bit), EI_DATA=1 (little-endian).
    if buf.len() < 64 || buf[4] != 2 || buf[5] != 1 {
        return None;
    }
    let e_shoff = usize::try_from(read_u64_le(buf, 40)?).ok()?;
    let e_shentsize = usize::from(read_u16_le(buf, 58)?);
    let e_shnum_raw = usize::from(read_u16_le(buf, 60)?);
    if e_shoff == 0 || e_shentsize < 64 {
        return None;
    }
    let shnum = if e_shnum_raw == 0 {
        // ELF extended section numbering stores real count in shdr[0].sh_size.
        let sh0 = buf.get(e_shoff..e_shoff.checked_add(e_shentsize)?)?;
        usize::try_from(read_u64_le(sh0, 32)?).ok()?
    } else {
        e_shnum_raw
    };
    let sh_table_bytes = shnum.checked_mul(e_shentsize)?;
    if e_shoff.checked_add(sh_table_bytes)? > buf.len() {
        return None;
    }

    let shdr = |idx: usize| -> Option<&[u8]> {
        if idx >= shnum {
            return None;
        }
        let off = e_shoff.checked_add(idx.checked_mul(e_shentsize)?)?;
        buf.get(off..off.checked_add(e_shentsize)?)
    };

    let mut found_symtab = false;
    for idx in 0..shnum {
        let s = shdr(idx)?;
        let sh_type = read_u32_le(s, 4)?;
        if sh_type != SHT_SYMTAB && sh_type != SHT_DYNSYM {
            continue;
        }
        found_symtab = true;
        let sym_off = usize::try_from(read_u64_le(s, 24)?).ok()?;
        let sym_size = usize::try_from(read_u64_le(s, 32)?).ok()?;
        let sh_link = usize::try_from(read_u32_le(s, 40)?).ok()?;
        let sym_entsize = usize::try_from(read_u64_le(s, 56)?).ok()?;
        if sym_entsize < 24 || sym_size % sym_entsize != 0 {
            return None;
        }
        let sym_bytes = buf.get(sym_off..sym_off.checked_add(sym_size)?)?;

        let str_shdr = shdr(sh_link)?;
        if read_u32_le(str_shdr, 4)? != SHT_STRTAB {
            return None;
        }
        let str_off = usize::try_from(read_u64_le(str_shdr, 24)?).ok()?;
        let str_size = usize::try_from(read_u64_le(str_shdr, 32)?).ok()?;
        let strtab = buf.get(str_off..str_off.checked_add(str_size)?)?;

        let count = sym_size / sym_entsize;
        for i in 0..count {
            let entry = &sym_bytes[i * sym_entsize..(i + 1) * sym_entsize];
            let st_name = usize::try_from(read_u32_le(entry, 0)?).ok()?;
            let st_shndx = read_u16_le(entry, 6)?;
            if st_shndx == SHN_UNDEF && st_name != 0 {
                let name = cstr_at(strtab, st_name)?;
                if is_cabi_symbol(name) {
                    return Some(true);
                }
            }
        }
    }
    // An ELF without any symbol table cannot be proven free of C-ABI references.
    if !found_symtab {
        return None;
    }
    Some(false)
}

/// Scans a Mach-O 64-bit little-endian object/dylib for undefined `beamc_cabi__*` symbols.
/// Returns `None` on malformed Mach-O so the caller fails open.
fn scan_macho64_le(buf: &[u8]) -> Option<bool> {
    if buf.len() < 32 {
        return None;
    }
    let ncmds = read_u32_le(buf, 16)? as usize;
    let sizeofcmds = read_u32_le(buf, 20)? as usize;
    let cmds_end = 32usize.checked_add(sizeofcmds)?;
    if cmds_end > buf.len() {
        return None;
    }

    let mut pos = 32usize;
    let mut found_symtab = false;
    for _ in 0..ncmds {
        if pos.checked_add(8)? > cmds_end {
            return None;
        }
        let cmd = read_u32_le(buf, pos)?;
        let cmdsize = read_u32_le(buf, pos + 4)? as usize;
        if cmdsize < 8 || pos.checked_add(cmdsize)? > cmds_end {
            return None;
        }
        if cmd == LC_SYMTAB {
            if cmdsize < 24 {
                return None;
            }
            found_symtab = true;
            let symoff = read_u32_le(buf, pos + 8)? as usize;
            let nsyms = read_u32_le(buf, pos + 12)? as usize;
            let stroff = read_u32_le(buf, pos + 16)? as usize;
            let strsize = read_u32_le(buf, pos + 20)? as usize;
            let sym_bytes = buf.get(symoff..symoff.checked_add(nsyms.checked_mul(16)?)?)?;
            let strtab = buf.get(stroff..stroff.checked_add(strsize)?)?;
            for i in 0..nsyms {
                let entry = &sym_bytes[i * 16..(i + 1) * 16];
                let n_strx = read_u32_le(entry, 0)? as usize;
                let n_type = entry[4];
                if (n_type & N_STAB) == 0 && (n_type & N_TYPE) == N_UNDF && n_strx != 0 {
                    let name = cstr_at(strtab, n_strx)?;
                    if is_cabi_symbol(name) {
                        return Some(true);
                    }
                }
            }
        }
        pos += cmdsize;
    }
    if !found_symtab {
        return None;
    }
    Some(false)
}

/// Pushes every architecture slice of a Mach-O Universal/Fat binary onto `stack`.
fn push_macho_fat_slices<'a>(buf: &'a [u8], is_64: bool, stack: &mut Vec<&'a [u8]>) -> bool {
    let Some(nfat) = read_u32_be(buf, 4).map(|v| v as usize) else {
        return false;
    };
    if nfat == 0 || nfat > 64 {
        return false;
    }
    let entry_size = if is_64 { 32 } else { 20 };
    let Some(table_end) = 8usize.checked_add(nfat.saturating_mul(entry_size)) else {
        return false;
    };
    if table_end > buf.len() {
        return false;
    }
    for i in 0..nfat {
        let base = 8 + i * entry_size;
        let (off, size) = if is_64 {
            let Some(o) = read_u64_be(buf, base + 8).and_then(|v| usize::try_from(v).ok()) else {
                return false;
            };
            let Some(s) = read_u64_be(buf, base + 16).and_then(|v| usize::try_from(v).ok()) else {
                return false;
            };
            (o, s)
        } else {
            let Some(o) = read_u32_be(buf, base + 8).map(|v| v as usize) else {
                return false;
            };
            let Some(s) = read_u32_be(buf, base + 12).map(|v| v as usize) else {
                return false;
            };
            (o, s)
        };
        let Some(end) = off.checked_add(size) else {
            return false;
        };
        let Some(slice) = buf.get(off..end) else {
            return false;
        };
        stack.push(slice);
    }
    true
}

/// Pushes every object member of a POSIX/GNU/BSD `ar` archive onto `stack`.
fn push_archive_members<'a>(buf: &'a [u8], stack: &mut Vec<&'a [u8]>) -> bool {
    let mut pos = AR_MAGIC.len();
    while pos < buf.len() {
        if pos + AR_HDR_LEN > buf.len() {
            return false;
        }
        let hdr = &buf[pos..pos + AR_HDR_LEN];
        if &hdr[58..60] != b"`\n" {
            return false;
        }
        let Ok(size_str) = std::str::from_utf8(&hdr[48..58]) else {
            return false;
        };
        let Ok(size) = size_str.trim().parse::<usize>() else {
            return false;
        };
        let payload_start = pos + AR_HDR_LEN;
        let Some(payload_end) = payload_start.checked_add(size) else {
            return false;
        };
        if payload_end > buf.len() {
            return false;
        }
        let raw_name = &hdr[0..16];
        let trimmed = trim_ascii_right(raw_name);
        let mut member = &buf[payload_start..payload_end];

        // Advance to next 2-byte aligned member header.
        pos = payload_end + (size & 1);

        // Skip GNU symbol table (`/`, `/SYM64/`) and long-filename table (`//`).
        if trimmed == b"/" || trimmed == b"//" || trimmed == b"/SYM64/" {
            continue;
        }
        // Handle BSD extended filename `#1/<len>`: actual payload follows `<len>` bytes.
        if let Some(len_bytes) = trimmed.strip_prefix(b"#1/") {
            let Ok(len_str) = std::str::from_utf8(len_bytes) else {
                return false;
            };
            let Ok(name_len) = len_str.trim().parse::<usize>() else {
                return false;
            };
            if name_len > member.len() {
                return false;
            }
            let ext_name = &member[..name_len];
            member = &member[name_len..];
            if ext_name.starts_with(b"__.SYMDEF") {
                continue;
            }
        } else if trimmed.starts_with(b"__.SYMDEF") {
            continue;
        }
        stack.push(member);
    }
    true
}

fn trim_ascii_right(mut s: &[u8]) -> &[u8] {
    while let Some(&last) = s.last() {
        if last == b' ' || last == 0 {
            s = &s[..s.len() - 1];
        } else {
            break;
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a minimal valid ELF64 little-endian relocatable object with the
    /// given `(name, shndx)` symbol entries.
    fn make_elf64_obj(syms: &[(&[u8], u16)]) -> Vec<u8> {
        let mut strtab = vec![0u8];
        let mut symtab = vec![0u8; 24]; // STN_UNDEF
        for &(name, shndx) in syms {
            let name_off = strtab.len() as u32;
            strtab.extend_from_slice(name);
            strtab.push(0);
            let mut ent = [0u8; 24];
            ent[0..4].copy_from_slice(&name_off.to_le_bytes());
            ent[4] = 0x10; // STB_GLOBAL | STT_NOTYPE
            ent[6..8].copy_from_slice(&shndx.to_le_bytes());
            symtab.extend_from_slice(&ent);
        }

        let sym_off = 64usize;
        let str_off = sym_off + symtab.len();
        let sh_off = (str_off + strtab.len()).next_multiple_of(8);

        let mut out = vec![0u8; sh_off + 3 * 64];
        out[0..4].copy_from_slice(ELF_MAGIC);
        out[4] = 2; // ELFCLASS64
        out[5] = 1; // ELFDATA2LSB
        out[6] = 1; // EV_CURRENT
        out[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
        out[40..48].copy_from_slice(&(sh_off as u64).to_le_bytes());
        out[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        out[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        out[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum

        out[sym_off..sym_off + symtab.len()].copy_from_slice(&symtab);
        out[str_off..str_off + strtab.len()].copy_from_slice(&strtab);

        // shdr[1]: SHT_SYMTAB linking to shdr[2]
        let s1 = sh_off + 64;
        out[s1 + 4..s1 + 8].copy_from_slice(&SHT_SYMTAB.to_le_bytes());
        out[s1 + 24..s1 + 32].copy_from_slice(&(sym_off as u64).to_le_bytes());
        out[s1 + 32..s1 + 40].copy_from_slice(&(symtab.len() as u64).to_le_bytes());
        out[s1 + 40..s1 + 44].copy_from_slice(&2u32.to_le_bytes()); // sh_link = 2
        out[s1 + 56..s1 + 64].copy_from_slice(&24u64.to_le_bytes()); // sh_entsize

        // shdr[2]: SHT_STRTAB
        let s2 = sh_off + 128;
        out[s2 + 4..s2 + 8].copy_from_slice(&SHT_STRTAB.to_le_bytes());
        out[s2 + 24..s2 + 32].copy_from_slice(&(str_off as u64).to_le_bytes());
        out[s2 + 32..s2 + 40].copy_from_slice(&(strtab.len() as u64).to_le_bytes());
        out
    }

    /// Build a minimal valid Mach-O 64-bit little-endian object with the given
    /// `(name, n_type)` symbol entries.
    fn make_macho64_obj(syms: &[(&[u8], u8)]) -> Vec<u8> {
        let mut strtab = vec![0u8];
        let mut symtab = Vec::new();
        for &(name, n_type) in syms {
            let strx = strtab.len() as u32;
            strtab.extend_from_slice(name);
            strtab.push(0);
            let mut ent = [0u8; 16];
            ent[0..4].copy_from_slice(&strx.to_le_bytes());
            ent[4] = n_type;
            symtab.extend_from_slice(&ent);
        }
        let lc_size = 24usize;
        let symoff = 32 + lc_size;
        let stroff = symoff + symtab.len();
        let mut out = vec![0u8; stroff + strtab.len()];
        out[0..4].copy_from_slice(&MH_MAGIC_64.to_le_bytes());
        out[16..20].copy_from_slice(&1u32.to_le_bytes()); // ncmds
        out[20..24].copy_from_slice(&(lc_size as u32).to_le_bytes()); // sizeofcmds
        // LC_SYMTAB
        out[32..36].copy_from_slice(&LC_SYMTAB.to_le_bytes());
        out[36..40].copy_from_slice(&(lc_size as u32).to_le_bytes());
        out[40..44].copy_from_slice(&(symoff as u32).to_le_bytes());
        out[44..48].copy_from_slice(&(syms.len() as u32).to_le_bytes());
        out[48..52].copy_from_slice(&(stroff as u32).to_le_bytes());
        out[52..56].copy_from_slice(&(strtab.len() as u32).to_le_bytes());
        out[symoff..symoff + symtab.len()].copy_from_slice(&symtab);
        out[stroff..stroff + strtab.len()].copy_from_slice(&strtab);
        out
    }

    fn make_ar(members: &[(&[u8], &[u8])]) -> Vec<u8> {
        let mut out = AR_MAGIC.to_vec();
        for &(name, data) in members {
            let mut hdr = [b' '; AR_HDR_LEN];
            hdr[..name.len()].copy_from_slice(name);
            let sz = format!("{}", data.len());
            hdr[48..48 + sz.len()].copy_from_slice(sz.as_bytes());
            hdr[58..60].copy_from_slice(b"`\n");
            out.extend_from_slice(&hdr);
            out.extend_from_slice(data);
            if data.len() & 1 == 1 {
                out.push(b'\n');
            }
        }
        out
    }

    #[test]
    fn elf_nif_object_does_not_need_cabi_wrappers() {
        let obj = make_elf64_obj(&[
            (b"enif_inspect_binary", SHN_UNDEF),
            (b"beamrt_register_static_nif", SHN_UNDEF),
            (b"nif_init", 1),
        ]);
        assert!(!bytes_need_cabi_wrappers(&obj));
    }

    #[test]
    fn elf_c_harness_object_needs_cabi_wrappers() {
        let obj = make_elf64_obj(&[
            (b"printf", SHN_UNDEF),
            (b"beamc_cabi__arith__fib__1", SHN_UNDEF),
        ]);
        assert!(bytes_need_cabi_wrappers(&obj));
    }

    #[test]
    fn macho_nif_and_c_harness_objects() {
        let nif = make_macho64_obj(&[
            (b"_enif_make_atom", 0x01), // N_EXT | N_UNDF
            (b"_nif_init", 0x0F),       // N_EXT | N_SECT
        ]);
        assert!(!bytes_need_cabi_wrappers(&nif));

        let harness = make_macho64_obj(&[
            (b"_beamc_cabi__bt__fib__1", 0x01), // N_EXT | N_UNDF
        ]);
        assert!(bytes_need_cabi_wrappers(&harness));
    }

    #[test]
    fn archive_scans_members_and_skips_symdef_tables() {
        let nif = make_elf64_obj(&[(b"enif_alloc", SHN_UNDEF)]);
        let harness = make_elf64_obj(&[(b"beamc_cabi__m__f__0", SHN_UNDEF)]);

        let clean_ar = make_ar(&[(b"/", &[0u8; 8]), (b"//", b"longname/\n"), (b"nif.o/", &nif)]);
        assert!(!bytes_need_cabi_wrappers(&clean_ar));

        let dirty_ar = make_ar(&[(b"/", &[0u8; 8]), (b"nif.o/", &nif), (b"h.o/", &harness)]);
        assert!(bytes_need_cabi_wrappers(&dirty_ar));

        // BSD extended name `#1/<len>` for `__.SYMDEF SORTED` + Mach-O member.
        let macho_nif = make_macho64_obj(&[(b"_enif_free", 0x01)]);
        let mut symdef_payload = b"__.SYMDEF SORTED".to_vec();
        symdef_payload.extend_from_slice(&[0u8; 8]);
        let mut bsd_member = b"long_nif_object.o\0\0\0".to_vec();
        bsd_member.extend_from_slice(&macho_nif);
        let bsd_ar = make_ar(&[(b"#1/16", &symdef_payload), (b"#1/20", &bsd_member)]);
        assert!(!bytes_need_cabi_wrappers(&bsd_ar));
    }

    #[test]
    fn unrecognized_or_corrupted_inputs_fail_open() {
        assert!(bytes_need_cabi_wrappers(b"int main(void) { return 0; }"));
        assert!(bytes_need_cabi_wrappers(b"!<thin>\n"));
        assert!(bytes_need_cabi_wrappers(b"\x7fELF\x02\x01\x01"));
        assert!(link_extra_needs_cabi_wrappers(&[PathBuf::from(
            "/nonexistent/beamc-cabi-scan-missing.o"
        )]));
    }
}
