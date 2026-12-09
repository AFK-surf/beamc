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
const GNU_LTO_SYM_PREFIX: &[u8] = b"__gnu_lto_";
const GNU_LTO_SEC_PREFIX: &[u8] = b".gnu.lto_";
const SHN_XINDEX: usize = 0xFFFF;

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
const N_SECT: u8 = 0x0E;
const N_EXT: u8 = 0x01;
const STB_GLOBAL: u8 = 1;
const NIF_INIT_SUFFIX: &[u8] = b"_nif_init";

/// Policy gate for `emit_cabi_wrappers`:
/// - Non-executable (`--emit obj`) always emits C-ABI wrappers.
/// - Non-standalone executables (no `--entry`, e.g. C harness providing `main`
///   that may look up `beamc_export_table.cabi`) always emit C-ABI wrappers
///   whenever `--link-extra` is non-empty.
/// - Standalone executables with `--link-extra` emit C-ABI wrappers only if
///   an external object/archive references `beamc_cabi__*` (or fails open).
pub fn should_emit_cabi_wrappers(emit_exe: bool, standalone: bool, extra: &[PathBuf]) -> bool {
    !emit_exe || (!extra.is_empty() && (!standalone || link_extra_needs_cabi_wrappers(extra)))
}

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
    walk_symbols(data, &mut |symbol| !symbol.defined && is_cabi_symbol(symbol.name))
}

/// A symbol table entry of a native object. `global` is only meaningful when `defined`.
struct Symbol<'a> {
    name: &'a [u8],
    defined: bool,
    global: bool,
}

/// Library names of the static NIF libraries in `--link-extra`: every defined global
/// `<name>_nif_init` (what `ERL_NIF_INIT` defines under `-DSTATIC_ERLANG_NIF`; Mach-O's
/// leading underscore removed), sorted and without duplicates. An undefined reference to
/// such a symbol, a local one and plain `nif_init` are not libraries. Only objects (`.o`)
/// and archives (`.a`) are looked at. An input that cannot be read or parsed contributes
/// nothing: its library can still be registered by hand.
pub fn link_extra_static_nifs(extra: &[PathBuf]) -> Vec<String> {
    let mut names = Vec::new();
    for path in extra {
        // A shared library is loaded by path, not linked in.
        if path.extension().is_none_or(|ext| ext != "o" && ext != "a") {
            continue;
        }
        if let Ok(bytes) = std::fs::read(path) {
            bytes_static_nifs(&bytes, &mut names);
        }
    }
    names.sort();
    names.dedup();
    names
}

/// Discover static libraries in the relocatable objects supplied to the Wasm linker.
pub fn wasm_link_extra_static_nifs(extra: &[PathBuf]) -> Result<Vec<String>, String> {
    let mut names = Vec::new();
    for path in extra {
        if path.extension().is_none_or(|ext| ext != "o" && ext != "a") {
            return Err(format!(
                "Wasm --link-extra requires a static Wasm .o or .a file (dynamic libraries are unsupported): {}",
                path.display()
            ));
        }
        let bytes = std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
        scan_wasm_static_nifs(&bytes, &mut names).ok_or_else(|| {
            format!(
                "{}: invalid Wasm relocatable object or archive",
                path.display()
            )
        })?;
    }
    names.sort();
    names.dedup();
    Ok(names)
}

fn scan_wasm_static_nifs(data: &[u8], names: &mut Vec<String>) -> Option<()> {
    let mut members = Vec::new();
    if data.starts_with(AR_MAGIC) {
        if !push_archive_members(data, &mut members) {
            return None;
        }
    } else {
        members.push(data);
    }
    // Publish names only after all members have been parsed.
    let mut found = Vec::new();
    for member in members {
        let mut object = WasmBytes(member.strip_prefix(b"\0asm\x01\0\0\0")?);
        let mut linking_seen = false;
        while !object.0.is_empty() {
            let kind = object.byte()?;
            let mut section = WasmBytes(object.block()?);
            if kind != 0 || section.block()? != b"linking" {
                continue;
            }
            if linking_seen || section.uleb()? != 2 {
                return None;
            }
            linking_seen = true;
            let mut symbols_seen = false;
            while !section.0.is_empty() {
                let kind = section.byte()?;
                let subsection = section.block()?;
                if kind == 8 {
                    if symbols_seen {
                        return None;
                    }
                    symbols_seen = true;
                    scan_wasm_symbols(WasmBytes(subsection), &mut found)?;
                }
            }
        }
        if !linking_seen {
            return None;
        }
    }
    names.extend(found);
    Some(())
}

// WebAssembly tool-conventions, linking v2, WASM_SYMBOL_TABLE.
fn scan_wasm_symbols(mut table: WasmBytes<'_>, names: &mut Vec<String>) -> Option<()> {
    const BINDING_MASK: u32 = 3;
    const COMMON: u32 = 3;
    const UNDEFINED: u32 = 0x10;
    const EXPLICIT_NAME: u32 = 0x40;

    for _ in 0..table.uleb()? {
        let kind = table.byte()?;
        let flags = table.uleb()?;
        let defined = flags & UNDEFINED == 0;
        match kind {
            0 | 2 | 4 | 5 => {
                table.uleb()?; // function, global, tag or table index
                if defined || flags & EXPLICIT_NAME != 0 {
                    let name = table.block()?;
                    if kind == 0 && defined && flags & BINDING_MASK == 0 {
                        if let Some(library) = nif_library_name(name) {
                            names.push(library.to_owned());
                        }
                    }
                }
            }
            1 => {
                table.block()?; // data symbol name
                if defined {
                    if flags & BINDING_MASK == COMMON {
                        table.uleb()?; // size
                        table.byte()?; // alignment
                    } else {
                        table.uleb()?; // segment
                        table.uleb()?; // offset
                        table.uleb()?; // size
                    }
                }
            }
            3 => {
                table.uleb()?; // section index
            }
            _ => return None,
        }
    }
    table.0.is_empty().then_some(())
}

struct WasmBytes<'a>(&'a [u8]);

impl<'a> WasmBytes<'a> {
    fn byte(&mut self) -> Option<u8> {
        let (&byte, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(byte)
    }

    fn uleb(&mut self) -> Option<u32> {
        let mut value = 0;
        for shift in (0..32).step_by(7) {
            let byte = self.byte()?;
            if shift == 28 && byte > 0x0f {
                return None;
            }
            value |= u32::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                return Some(value);
            }
        }
        None
    }

    fn block(&mut self) -> Option<&'a [u8]> {
        let size = self.uleb()? as usize;
        let (block, rest) = self.0.split_at_checked(size)?;
        self.0 = rest;
        Some(block)
    }
}

pub(crate) fn bytes_static_nifs(data: &[u8], names: &mut Vec<String>) {
    let macho = is_macho(data);
    walk_symbols(data, &mut |symbol| {
        if symbol.defined && symbol.global {
            let name = if macho {
                symbol.name.strip_prefix(b"_")
            } else {
                Some(symbol.name)
            };
            let library = name.and_then(nif_library_name);
            if let Some(library) = library {
                names.push(library.to_owned());
            }
        }
        false
    });
}

fn nif_library_name(name: &[u8]) -> Option<&str> {
    let library = name.strip_suffix(NIF_INIT_SUFFIX)?;
    if library.is_empty() || !library.iter().copied().all(is_c_ident) {
        return None;
    }
    std::str::from_utf8(library).ok()
}

fn is_c_ident(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// Whether the first object in `data` (itself, or an archive's or fat binary's first
/// member) is Mach-O: its C symbols carry a leading underscore.
fn is_macho(data: &[u8]) -> bool {
    let mut found = None;
    walk_objects(data, &mut |object| {
        found.get_or_insert(!object.starts_with(ELF_MAGIC));
        true
    });
    found.unwrap_or(false)
}

/// Visits every symbol of every object in `data` until `visit` returns `true`. Returns
/// `true` then, and also when a container or object cannot be parsed.
fn walk_symbols(data: &[u8], visit: &mut dyn FnMut(&Symbol<'_>) -> bool) -> bool {
    walk_objects(data, &mut |object| {
        let scanned = if object.starts_with(ELF_MAGIC) {
            scan_elf64_le(object, visit)
        } else {
            scan_macho64_le(object, visit)
        };
        scanned != Some(false)
    })
}

/// Visits every ELF or Mach-O 64 object in `data` (through archives and fat binaries) until
/// `visit` returns `true`. Returns `true` then, and for anything that is not such an object.
fn walk_objects<'a>(data: &'a [u8], visit: &mut dyn FnMut(&'a [u8]) -> bool) -> bool {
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
        if buf.starts_with(ELF_MAGIC)
            || (buf.len() >= 4
                && u32::from_le_bytes([buf[0], buf[1], buf[2], buf[3]]) == MH_MAGIC_64)
        {
            if visit(buf) {
                return true;
            }
            continue;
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

/// Visits the symbols of an ELF64 little-endian object/shared library; `Some(true)` as soon
/// as `visit` returns `true`. Returns `None` on malformed/unsupported ELF so the caller
/// fails open.
fn scan_elf64_le(buf: &[u8], visit: &mut dyn FnMut(&Symbol<'_>) -> bool) -> Option<bool> {
    // ELF64 header is 64 bytes: EI_CLASS=2 (64-bit), EI_DATA=1 (little-endian).
    if buf.len() < 64 || buf[4] != 2 || buf[5] != 1 {
        return None;
    }
    let e_shoff = usize::try_from(read_u64_le(buf, 40)?).ok()?;
    let e_shentsize = usize::from(read_u16_le(buf, 58)?);
    let e_shnum_raw = usize::from(read_u16_le(buf, 60)?);
    let e_shstrndx_raw = usize::from(read_u16_le(buf, 62)?);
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

    // Fail open on GCC LTO objects whose `.gnu.lto_*` sections hide real symbol refs.
    let shstrndx = if e_shstrndx_raw == SHN_XINDEX {
        usize::try_from(read_u32_le(shdr(0)?, 40)?).ok()?
    } else {
        e_shstrndx_raw
    };
    let shstrtab = if shstrndx != 0 && shstrndx < shnum {
        let s = shdr(shstrndx)?;
        if read_u32_le(s, 4)? == SHT_STRTAB {
            let off = usize::try_from(read_u64_le(s, 24)?).ok()?;
            let sz = usize::try_from(read_u64_le(s, 32)?).ok()?;
            buf.get(off..off.checked_add(sz)?)
        } else {
            None
        }
    } else {
        None
    };

    let mut found_symtab = false;
    for idx in 0..shnum {
        let s = shdr(idx)?;
        if let Some(shstr) = shstrtab {
            let sh_name = usize::try_from(read_u32_le(s, 0)?).ok()?;
            if sh_name != 0
                && cstr_at(shstr, sh_name).is_some_and(|n| n.starts_with(GNU_LTO_SEC_PREFIX))
            {
                return None;
            }
        }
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
            if st_name == 0 {
                continue;
            }
            let name = cstr_at(strtab, st_name)?;
            // GCC slim LTO emits `__gnu_lto_slim` (typically SHN_COMMON) while hiding
            // actual undefined references in GIMPLE bytecode: fail open.
            if name.starts_with(GNU_LTO_SYM_PREFIX) {
                return None;
            }
            let st_shndx = read_u16_le(entry, 6)?;
            let symbol = Symbol {
                name,
                defined: st_shndx != SHN_UNDEF,
                global: entry[4] >> 4 == STB_GLOBAL,
            };
            if visit(&symbol) {
                return Some(true);
            }
        }
    }
    // An ELF without any symbol table cannot be proven free of C-ABI references.
    if !found_symtab {
        return None;
    }
    Some(false)
}

/// Visits the symbols of a Mach-O 64-bit little-endian object/dylib; `Some(true)` as soon
/// as `visit` returns `true`. Returns `None` on malformed Mach-O so the caller fails open.
fn scan_macho64_le(buf: &[u8], visit: &mut dyn FnMut(&Symbol<'_>) -> bool) -> Option<bool> {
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
                if (n_type & N_STAB) == 0 && n_strx != 0 {
                    let kind = n_type & N_TYPE;
                    if kind != N_UNDF && kind != N_SECT {
                        continue;
                    }
                    let symbol = Symbol {
                        name: cstr_at(strtab, n_strx)?,
                        defined: kind == N_SECT,
                        global: n_type & N_EXT != 0,
                    };
                    if visit(&symbol) {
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

    fn wasm_obj(symbols: &[u8]) -> Vec<u8> {
        let mut linking = b"\x07linking\x02\x08".to_vec();
        // Padded LEB sizes are permitted and used by LLVM.
        linking.extend_from_slice(&[symbols.len() as u8 | 0x80, 0]);
        linking.extend_from_slice(symbols);
        let mut object = b"\0asm\x01\0\0\0\0".to_vec();
        object.push(linking.len() as u8);
        object.extend(linking);
        object
    }

    #[test]
    fn wasm_nif_symbols_must_be_defined_global_functions() {
        let obj = wasm_obj(
            concat!(
                "\x06",
                "\x00\x04\x01\x0cfoo_nif_init", // hidden global function
                "\x00\x02\x02\x0elocal_nif_init",
                "\x00\x50\x00\x0cref_nif_init", // explicit undefined function
                "\x00\x10\x01",                 // implicit undefined name, no string
                "\x01\x00\x0cdat_nif_init\x00\x00\x04",
                "\x00\x00\x04\x08nif_init",
            )
            .as_bytes(),
        );
        let mut names = Vec::new();
        assert_eq!(scan_wasm_static_nifs(&obj, &mut names), Some(()));
        assert_eq!(names, ["foo"]);
        names.clear();
        let archive = make_ar(&[(b"/", &[0; 8]), (b"//", b"longname/\n"), (b"/0", &obj)]);
        assert_eq!(scan_wasm_static_nifs(&archive, &mut names), Some(()));
        assert_eq!(names, ["foo"]);
    }

    #[test]
    fn malformed_wasm_nif_objects_do_not_publish_partial_names() {
        let good = wasm_obj(b"\x01\x00\x00\x01\x0cfoo_nif_init");
        let bad = wasm_obj(b"\x02\x00\x00\x01\x0cfoo_nif_init\x00\xff\xff\xff\xff\x10");
        let mut names = Vec::new();
        assert_eq!(scan_wasm_static_nifs(&bad, &mut names), None);
        assert!(names.is_empty());
        for n in 0..good.len() {
            assert_eq!(scan_wasm_static_nifs(&good[..n], &mut names), None);
        }
        let archive = make_ar(&[(b"bad.o/", &bad), (b"good.o/", &good)]);
        assert_eq!(scan_wasm_static_nifs(&archive, &mut names), None);
        assert!(names.is_empty());
    }

    fn static_nifs(data: &[u8]) -> Vec<String> {
        let mut names = Vec::new();
        bytes_static_nifs(data, &mut names);
        names
    }

    #[test]
    fn static_nif_libraries_are_the_defined_global_init_symbols() {
        let elf = make_elf64_obj(&[
            (b"crypto_nif_init", 1),
            (b"asn1rt_nif_nif_init", 1),
            (b"other_nif_init", SHN_UNDEF), // a reference, not a library
            (b"nif_init", 1),               // a dynamic library's entry
            (b"_nif_init", 1),
            (b"enif_alloc", SHN_UNDEF),
        ]);
        assert_eq!(static_nifs(&elf), ["crypto", "asn1rt_nif"]);

        let macho = make_macho64_obj(&[
            (b"_crypto_nif_init", 0x0F),  // N_EXT | N_SECT
            (b"_hidden_nif_init", 0x0E),  // N_SECT, not external
            (b"_wanted_nif_init", 0x01),  // N_EXT | N_UNDF
            (b"_nif_init", 0x0F),
            (b"bare_nif_init", 0x0F), // not a C symbol on Mach-O
        ]);
        assert_eq!(static_nifs(&macho), ["crypto"]);

        let archive = make_ar(&[(b"/", &[0u8; 8]), (b"a.o/", &elf), (b"b.o/", &elf)]);
        let dir = std::env::temp_dir().join(format!("beamc-static-nifs-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("libnifs.a");
        std::fs::write(&path, &archive).unwrap();
        // The same symbols in a shared library are not a static library.
        let shared = dir.join("libnifs.so");
        std::fs::write(&shared, make_elf64_obj(&[(b"shared_nif_init", 1)])).unwrap();
        let found = link_extra_static_nifs(&[path, dir.join("missing.a"), shared]);
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(found, ["asn1rt_nif", "crypto"]);
        assert!(static_nifs(b"int main(void) { return 0; }").is_empty());
    }

    #[test]
    fn local_elf_init_symbol_is_not_a_static_nif_library() {
        let mut elf = make_elf64_obj(&[(b"crypto_nif_init", 1)]);
        // The one symbol follows the null entry at offset 64: make it STB_LOCAL.
        assert_eq!(elf[64 + 24 + 4], 0x10);
        elf[64 + 24 + 4] = 0;
        assert!(static_nifs(&elf).is_empty());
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

    #[test]
    fn elf_gnu_lto_slim_symbol_and_section_fail_open() {
        // GCC slim LTO marks objects with `__gnu_lto_slim` (SHN_COMMON = 0xFFF2).
        let lto_sym = make_elf64_obj(&[
            (b"__gnu_lto_slim", 0xFFF2),
            (b"enif_alloc", SHN_UNDEF),
        ]);
        assert!(bytes_need_cabi_wrappers(&lto_sym));

        // `.gnu.lto_*` section name in shstrtab also triggers fail-open.
        let mut obj = make_elf64_obj(&[(b"enif_alloc", SHN_UNDEF)]);
        let sh_off = u64::from_le_bytes(obj[40..48].try_into().unwrap()) as usize;
        let lto_sec = b"\0.gnu.lto_.symtab\0";
        let new_str_off = obj.len();
        obj.extend_from_slice(lto_sec);
        // Add a 4th section (shdr[3]) as shstrtab and point e_shstrndx = 3.
        let new_sh_off = obj.len().next_multiple_of(8);
        obj.resize(new_sh_off + 4 * 64, 0);
        let old_sh = obj[sh_off..sh_off + 3 * 64].to_vec();
        obj[new_sh_off..new_sh_off + 3 * 64].copy_from_slice(&old_sh);
        // shdr[1].sh_name = 1 -> ".gnu.lto_.symtab"
        obj[new_sh_off + 64..new_sh_off + 68].copy_from_slice(&1u32.to_le_bytes());
        // shdr[3]: SHT_STRTAB pointing to `lto_sec`
        let s3 = new_sh_off + 192;
        obj[s3 + 4..s3 + 8].copy_from_slice(&SHT_STRTAB.to_le_bytes());
        obj[s3 + 24..s3 + 32].copy_from_slice(&(new_str_off as u64).to_le_bytes());
        obj[s3 + 32..s3 + 40].copy_from_slice(&(lto_sec.len() as u64).to_le_bytes());
        obj[40..48].copy_from_slice(&(new_sh_off as u64).to_le_bytes());
        obj[60..62].copy_from_slice(&4u16.to_le_bytes()); // e_shnum = 4
        obj[62..64].copy_from_slice(&3u16.to_le_bytes()); // e_shstrndx = 3
        assert!(bytes_need_cabi_wrappers(&obj));
    }

    #[test]
    fn elf_dynsym_and_extended_shnum_zero() {
        // SHT_DYNSYM (type 11) with undefined `beamc_cabi__*` must be detected.
        let mut dynsym = make_elf64_obj(&[(b"beamc_cabi__dyn__f__1", SHN_UNDEF)]);
        let sh_off = u64::from_le_bytes(dynsym[40..48].try_into().unwrap()) as usize;
        dynsym[sh_off + 64 + 4..sh_off + 64 + 8].copy_from_slice(&SHT_DYNSYM.to_le_bytes());
        assert!(bytes_need_cabi_wrappers(&dynsym));

        // Extended section numbering: e_shnum == 0, real count in shdr[0].sh_size.
        let mut ext_clean = make_elf64_obj(&[(b"enif_alloc", SHN_UNDEF)]);
        let sh_off = u64::from_le_bytes(ext_clean[40..48].try_into().unwrap()) as usize;
        ext_clean[60..62].copy_from_slice(&0u16.to_le_bytes());
        ext_clean[sh_off + 32..sh_off + 40].copy_from_slice(&3u64.to_le_bytes());
        assert!(!bytes_need_cabi_wrappers(&ext_clean));

        let mut ext_dirty = make_elf64_obj(&[(b"beamc_cabi__ext__f__0", SHN_UNDEF)]);
        let sh_off = u64::from_le_bytes(ext_dirty[40..48].try_into().unwrap()) as usize;
        ext_dirty[60..62].copy_from_slice(&0u16.to_le_bytes());
        ext_dirty[sh_off + 32..sh_off + 40].copy_from_slice(&3u64.to_le_bytes());
        assert!(bytes_need_cabi_wrappers(&ext_dirty));
    }

    #[test]
    fn macho_fat_binary_scans_all_slices() {
        let make_fat = |slices: &[&[u8]]| -> Vec<u8> {
            let hdr_len = 8 + slices.len() * 20;
            let mut out = vec![0u8; hdr_len];
            out[0..4].copy_from_slice(&FAT_MAGIC_BE.to_be_bytes());
            out[4..8].copy_from_slice(&(slices.len() as u32).to_be_bytes());
            for (i, s) in slices.iter().enumerate() {
                let off = out.len() as u32;
                let sz = s.len() as u32;
                let base = 8 + i * 20;
                out[base + 8..base + 12].copy_from_slice(&off.to_be_bytes());
                out[base + 12..base + 16].copy_from_slice(&sz.to_be_bytes());
                out.extend_from_slice(s);
            }
            out
        };
        let clean_slice = make_macho64_obj(&[(b"_enif_make_int", 0x01)]);
        let dirty_slice = make_macho64_obj(&[(b"_beamc_cabi__fat__f__1", 0x01)]);

        assert!(!bytes_need_cabi_wrappers(&make_fat(&[&clean_slice, &clean_slice])));
        assert!(bytes_need_cabi_wrappers(&make_fat(&[&clean_slice, &dirty_slice])));
    }

    #[test]
    fn archive_gnu_long_member_name_scans_member() {
        let nif = make_elf64_obj(&[(b"enif_alloc", SHN_UNDEF)]);
        let harness = make_elf64_obj(&[(b"beamc_cabi__long__f__1", SHN_UNDEF)]);
        let longtab = b"very_long_nif_object_name.o/\nvery_long_harness_name.o/\n";

        let clean = make_ar(&[(b"//", longtab), (b"/0", &nif)]);
        assert!(!bytes_need_cabi_wrappers(&clean));

        let dirty = make_ar(&[(b"//", longtab), (b"/0", &nif), (b"/29", &harness)]);
        assert!(bytes_need_cabi_wrappers(&dirty));
    }

    #[test]
    fn should_emit_cabi_wrappers_gates_only_standalone_exe() {
        let tmp = std::env::temp_dir().join(format!(
            "beamc-cabi-scan-gate-{}.o",
            std::process::id()
        ));
        let nif = make_elf64_obj(&[(b"enif_inspect_binary", SHN_UNDEF)]);
        std::fs::write(&tmp, &nif).expect("write temp nif object");
        let extra = vec![tmp.clone()];

        // Standalone exe + static NIF -> skip C-ABI wrappers.
        assert!(!should_emit_cabi_wrappers(true, true, &extra));
        // Non-standalone exe (e.g. C harness providing main without --entry) -> keep wrappers.
        assert!(should_emit_cabi_wrappers(true, false, &extra));
        // Object emission (`--emit obj`) -> always keep wrappers.
        assert!(should_emit_cabi_wrappers(false, false, &extra));
        // Standalone exe with no `--link-extra` -> skip wrappers.
        assert!(!should_emit_cabi_wrappers(true, true, &[]));

        let _ = std::fs::remove_file(&tmp);
    }
}
