//! Pure-Rust Mach-O 64-bit relocatable object writer (`CPU_TYPE_ARM64`, `MH_OBJECT`).
//!
//! One unnamed `LC_SEGMENT_64` holding `__TEXT,__text`, `__TEXT,__const` (pure tables) and
//! `__DATA,__const` (tables with `ARM64_RELOC_UNSIGNED` pointers), plus `LC_BUILD_VERSION`,
//! `LC_SYMTAB` and `LC_DYSYMTAB`. Calls to runtime helpers use `ARM64_RELOC_BRANCH26`;
//! `ARM64_RELOC_PAGE21` / `ARM64_RELOC_PAGEOFF12` are supported for `adrp`/`add` pairs.
//! All symbol names get the Darwin leading `_`.
//! `MH_SUBSECTIONS_VIA_SYMBOLS` is deliberately *not* set: intra-object branches between compiled
//! functions are resolved by the encoder, so the linker must keep `__text` contiguous.

use crate::obj_elf::{pad_native_text, TEXT_ALIGN, TEXT_ALIGN_LOG2};
use crate::obj_literals::LiteralStream;
use crate::obj_pcln::PackedPcln;
use crate::obj_stackmap::{metadata_descriptor, SharedStackRoots};
use crate::obj_startup::{has_compact_exports, write_metadata_version};
use beamc_core::encode::{CompiledProgram, RelocKind, SymSection};
use beamc_core::Target;

pub const MH_MAGIC_64: u32 = 0xFEED_FACF;
pub const CPU_TYPE_ARM64: u32 = 0x0100_000C;
pub const MH_OBJECT: u32 = 1;
pub const LC_SEGMENT_64: u32 = 0x19;
pub const LC_SYMTAB: u32 = 0x2;
pub const LC_DYSYMTAB: u32 = 0xB;
pub const LC_BUILD_VERSION: u32 = 0x32;
pub const ARM64_RELOC_UNSIGNED: u32 = 0;
pub const ARM64_RELOC_BRANCH26: u32 = 2;
pub const ARM64_RELOC_PAGE21: u32 = 3;
pub const ARM64_RELOC_PAGEOFF12: u32 = 4;
const N_EXT: u8 = 0x01;
const N_SECT: u8 = 0x0E;
const S_ZEROFILL: u32 = 1;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const PLATFORM_MACOS: u32 = 1;
/// Minimum macOS 11.0 (encoded `xxxx.yy.zz`).
const MIN_OS: u32 = 0x000B_0000;

fn u32le(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn u64le(b: &mut Vec<u8>, v: u64) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn name16(b: &mut Vec<u8>, s: &str) {
    let mut n = [0u8; 16];
    n[..s.len()].copy_from_slice(s.as_bytes());
    b.extend_from_slice(&n);
}
fn align_up(v: usize, a: usize) -> usize {
    v.div_ceil(a) * a
}

struct NSym<'a> {
    /// The symbol's name without the Mach-O `_` prefix (written as `_` + `raw`).
    raw: &'a str,
    ty: u8,
    sect: u8,
    value: u64,
}

fn reloc_info(sym: u32, pcrel: bool, len_log2: u32, ext: bool, ty: u32) -> u32 {
    (sym & 0x00FF_FFFF)
        | ((pcrel as u32) << 24)
        | (len_log2 << 25)
        | ((ext as u32) << 27)
        | (ty << 28)
}

/// Serialize a compiled program as a Mach-O arm64 relocatable object.
pub fn write_macho(p: &CompiledProgram) -> Result<Vec<u8>, String> {
    if p.target != Target::MacOSAArch64 {
        return Err("Mach-O writer only supports macOS AArch64".into());
    }
    let metadata = metadata_descriptor(p);
    let level = crate::standalone_metadata_compression(metadata.is_some());
    let literal_stream = LiteralStream::compress(p, level, metadata.is_some());
    let stream = literal_stream.as_ref();
    let packed_pcln = PackedPcln::compress(p, level, metadata.is_some());
    let pcln = packed_pcln.as_ref();
    let shared_roots = metadata.and_then(|descriptor| SharedStackRoots::encode(p, descriptor));
    let stack = shared_roots.as_ref();
    let rodata_len = LiteralStream::rodata_len(stream, pcln, stack, p);
    // Section addresses (object-file virtual layout starts at 0).
    let text_addr = 0usize;
    let text_len = align_up(p.text.len(), TEXT_ALIGN);
    let const_addr = text_addr + text_len;
    let data_addr = align_up(const_addr + rodata_len, 8);
    let data_end = data_addr + p.relro.len();
    let literal_addr = align_up(data_end, 8);
    let has_literal_bss = p.literal_bss_size != 0;
    let pure_bss_size = stream.map_or(0, LiteralStream::pure_bss_size);
    let has_pure_bss = pure_bss_size != 0;
    debug_assert!(!has_pure_bss || has_literal_bss);
    let after_literal_bss = if has_literal_bss {
        literal_addr + p.literal_bss_size as usize
    } else {
        data_end
    };
    let pure_literal_addr = align_up(
        after_literal_bss,
        beamc_core::abi_names::tables::PURE_LITERAL_BSS_ALIGN,
    );
    let vmsize = if has_pure_bss {
        pure_literal_addr + pure_bss_size as usize
    } else {
        after_literal_bss
    };
    let sect_addr = |s: SymSection| match s {
        SymSection::Text => text_addr,
        SymSection::Rodata => const_addr,
        SymSection::Relro => data_addr,
        SymSection::Bss => literal_addr,
    };
    let sect_ord = |s: SymSection| match s {
        SymSection::Text => 1u8,
        SymSection::Rodata => 2u8,
        SymSection::Relro => 3u8,
        SymSection::Bss => 4u8,
    };
    // Symbols: locals, external definitions (sorted), undefined (sorted). Names are kept
    // unprefixed (borrowed from `p`): `_` + name orders and compares exactly as name, so
    // no per-symbol / per-relocation `format!` is needed (Track 10B).
    let mut locals = Vec::new();
    let mut extdefs = Vec::new();
    for d in &p.symbols {
        let (sect, value) = if let Some(off) = stream.and_then(|s| s.pure_bss_offset(d)) {
            (5u8, (pure_literal_addr + off as usize) as u64)
        } else {
            (
                sect_ord(d.section),
                (sect_addr(d.section) + LiteralStream::symbol_offset(stream, pcln, stack, d) as usize)
                    as u64,
            )
        };
        let s = NSym {
            raw: d.name.as_str(),
            ty: if d.global { N_SECT | N_EXT } else { N_SECT },
            sect,
            value,
        };
        if d.global {
            extdefs.push(s);
        } else {
            locals.push(s);
        }
    }
    extdefs.sort_by(|a, b| a.raw.cmp(b.raw));
    // Name -> first symbol index (locals, then external definitions, then undefined).
    let mut index_of: std::collections::HashMap<
        &str,
        u32,
        std::hash::BuildHasherDefault<crate::obj_elf::NameHasher>,
    > = std::collections::HashMap::with_capacity_and_hasher(
        p.symbols.len() + p.symbols.len() / 4 + 64,
        Default::default(),
    );
    for (i, s) in locals.iter().chain(extdefs.iter()).enumerate() {
        index_of.entry(s.raw).or_insert(i as u32);
    }
    let mut undefs: Vec<&str> = Vec::new();
    for r in p.relocs.iter().chain(p.relro_relocs.iter()) {
        let n = r.symbol.as_str();
        if !index_of.contains_key(n) {
            // Provisional entry marks it seen; its index is assigned after sorting.
            index_of.insert(n, u32::MAX);
            undefs.push(n);
        }
    }
    undefs.sort_unstable();
    let nlocal = locals.len();
    let nextdef = extdefs.len();
    let ndef = nlocal + nextdef;
    for (k, u) in undefs.iter().enumerate() {
        index_of.insert(u, (ndef + k) as u32);
    }
    let mut all: Vec<NSym> = locals;
    all.extend(extdefs);
    for u in &undefs {
        all.push(NSym {
            raw: u,
            ty: N_EXT,
            sect: 0,
            value: 0,
        });
    }
    let sym_index = |name: &str| -> Option<u32> { index_of.get(name).copied() };
    // Relocations (implicit addends are written into the section contents).
    let mut text = p.text.clone();
    let mut text_relocs = Vec::new();
    for r in &p.relocs {
        let si = sym_index(&r.symbol).ok_or("unknown relocation symbol")?;
        let (ty, pcrel, len) = match r.kind {
            RelocKind::AArch64Call26 => (ARM64_RELOC_BRANCH26, true, 2),
            RelocKind::AArch64AdrpPage21 => (ARM64_RELOC_PAGE21, true, 2),
            RelocKind::AArch64AddLo12 => (ARM64_RELOC_PAGEOFF12, false, 2),
            RelocKind::Abs64 => {
                text[r.offset as usize..r.offset as usize + 8]
                    .copy_from_slice(&(r.addend as u64).to_le_bytes());
                (ARM64_RELOC_UNSIGNED, false, 3)
            }
            RelocKind::X86PcRel32 | RelocKind::X86Pc32 => {
                return Err("x86 relocation in Mach-O arm64 object".into())
            }
        };
        if r.addend != 0 && r.kind != RelocKind::Abs64 {
            return Err("non-zero addend on arm64 branch/page relocation is not supported".into());
        }
        u32le(&mut text_relocs, r.offset);
        u32le(&mut text_relocs, reloc_info(si, pcrel, len, true, ty));
    }
    let mut relro = p.relro.clone();
    let mut data_relocs = Vec::new();
    for r in &p.relro_relocs {
        if r.kind != RelocKind::Abs64 {
            return Err("only absolute pointers are supported in __DATA,__const".into());
        }
        let si = sym_index(&r.symbol).ok_or("unknown relocation symbol")?;
        relro[r.offset as usize..r.offset as usize + 8]
            .copy_from_slice(&(r.addend as u64).to_le_bytes());
        u32le(&mut data_relocs, r.offset);
        u32le(
            &mut data_relocs,
            reloc_info(si, false, 3, true, ARM64_RELOC_UNSIGNED),
        );
    }
    // String table and nlist entries.
    let mut strtab = Vec::with_capacity(2 + all.iter().map(|s| s.raw.len() + 2).sum::<usize>() + 8);
    strtab.extend_from_slice(&[b' ', 0u8]);
    let mut nlist = Vec::with_capacity(all.len() * 16);
    for s in &all {
        let off = strtab.len() as u32;
        strtab.push(b'_');
        strtab.extend_from_slice(s.raw.as_bytes());
        strtab.push(0);
        u32le(&mut nlist, off);
        nlist.push(s.ty);
        nlist.push(s.sect);
        nlist.extend_from_slice(&0u16.to_le_bytes());
        u64le(&mut nlist, s.value);
    }
    while strtab.len() % 8 != 0 {
        strtab.push(0);
    }
    // File layout.
    let nsects = 3 + usize::from(has_literal_bss) + usize::from(has_pure_bss);
    let seg_cmd = 72 + 80 * nsects;
    let sizeofcmds = seg_cmd + 24 + 24 + 80;
    let fileoff = align_up(32 + sizeofcmds, TEXT_ALIGN);
    let reloc_text_off = align_up(fileoff + data_end, 8);
    let reloc_data_off = reloc_text_off + text_relocs.len();
    let symoff = align_up(reloc_data_off + data_relocs.len(), 8);
    let stroff = symoff + nlist.len();
    let total = stroff + strtab.len();

    let mut out = Vec::with_capacity(total);
    // mach_header_64
    u32le(&mut out, MH_MAGIC_64);
    u32le(&mut out, CPU_TYPE_ARM64);
    u32le(&mut out, 0);
    u32le(&mut out, MH_OBJECT);
    u32le(&mut out, 4);
    u32le(&mut out, sizeofcmds as u32);
    u32le(&mut out, 0);
    u32le(&mut out, 0);
    // LC_SEGMENT_64
    u32le(&mut out, LC_SEGMENT_64);
    u32le(&mut out, seg_cmd as u32);
    name16(&mut out, "");
    u64le(&mut out, 0);
    u64le(&mut out, vmsize as u64);
    u64le(&mut out, fileoff as u64);
    u64le(&mut out, data_end as u64);
    u32le(&mut out, 7);
    u32le(&mut out, 7);
    u32le(&mut out, nsects as u32);
    u32le(&mut out, 0);
    #[allow(clippy::too_many_arguments)]
    fn section(
        out: &mut Vec<u8>,
        sect: &str,
        seg: &str,
        addr: usize,
        size: usize,
        off: usize,
        align_log2: u32,
        reloff: usize,
        nreloc: usize,
        flags: u32,
    ) {
        name16(out, sect);
        name16(out, seg);
        u64le(out, addr as u64);
        u64le(out, size as u64);
        u32le(out, off as u32);
        u32le(out, align_log2);
        u32le(out, if nreloc == 0 { 0 } else { reloff as u32 });
        u32le(out, nreloc as u32);
        u32le(out, flags);
        u32le(out, 0);
        u32le(out, 0);
        u32le(out, 0);
    }
    section(
        &mut out,
        "__text",
        "__TEXT",
        text_addr,
        text_len,
        fileoff + text_addr,
        TEXT_ALIGN_LOG2,
        reloc_text_off,
        text_relocs.len() / 8,
        S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS,
    );
    section(
        &mut out,
        "__const",
        "__TEXT",
        const_addr,
        rodata_len,
        fileoff + const_addr,
        3,
        0,
        0,
        0,
    );
    section(
        &mut out,
        "__const",
        "__DATA",
        data_addr,
        relro.len(),
        fileoff + data_addr,
        3,
        reloc_data_off,
        data_relocs.len() / 8,
        0,
    );
    if has_literal_bss {
        section(
            &mut out,
            "__beamc_literals",
            "__DATA",
            literal_addr,
            p.literal_bss_size as usize,
            0,
            3,
            0,
            0,
            S_ZEROFILL,
        );
    }
    if has_pure_bss {
        section(
            &mut out,
            "__beamc_pure_lit",
            "__DATA",
            pure_literal_addr,
            pure_bss_size as usize,
            0,
            16,
            0,
            0,
            S_ZEROFILL,
        );
    }
    // LC_BUILD_VERSION
    u32le(&mut out, LC_BUILD_VERSION);
    u32le(&mut out, 24);
    u32le(&mut out, PLATFORM_MACOS);
    u32le(&mut out, MIN_OS);
    u32le(&mut out, MIN_OS);
    u32le(&mut out, 0);
    // LC_SYMTAB
    u32le(&mut out, LC_SYMTAB);
    u32le(&mut out, 24);
    u32le(&mut out, symoff as u32);
    u32le(&mut out, all.len() as u32);
    u32le(&mut out, stroff as u32);
    u32le(&mut out, strtab.len() as u32);
    // LC_DYSYMTAB
    u32le(&mut out, LC_DYSYMTAB);
    u32le(&mut out, 80);
    u32le(&mut out, 0);
    u32le(&mut out, nlocal as u32);
    u32le(&mut out, nlocal as u32);
    u32le(&mut out, nextdef as u32);
    u32le(&mut out, (nlocal + nextdef) as u32);
    u32le(&mut out, undefs.len() as u32);
    for _ in 0..12 {
        u32le(&mut out, 0);
    }
    debug_assert_eq!(out.len(), 32 + sizeofcmds);
    out.resize(fileoff, 0);
    out.extend_from_slice(&text);
    pad_native_text(&mut out, text.len(), p.target)?;
    debug_assert_eq!(out.len(), fileoff + const_addr);
    LiteralStream::write_rodata(stream, pcln, stack, &p.rodata, &mut out);
    out.resize(fileoff + data_addr, 0);
    LiteralStream::write_relro(stream, &relro, &mut out);
    let compact_metadata = metadata.is_some()
        && (has_compact_exports(p) || stream.is_some_and(LiteralStream::uses_literal_columns));
    write_metadata_version(
        metadata,
        pcln,
        stack,
        compact_metadata,
        &mut out[fileoff + data_addr..],
    );
    out.resize(reloc_text_off, 0);
    out.extend_from_slice(&text_relocs);
    out.extend_from_slice(&data_relocs);
    out.resize(symoff, 0);
    out.extend_from_slice(&nlist);
    out.extend_from_slice(&strtab);
    debug_assert_eq!(out.len(), total);
    Ok(out)
}

/// Structural view of a Mach-O object (for tests and tooling).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachoSummary {
    pub cputype: u32,
    pub filetype: u32,
    pub sections: Vec<(String, String, u64, u64, u32, u32)>,
    pub symbols: Vec<(String, u8, u8, u64)>,
    /// `(section index (1-based), r_address, symbolnum, pcrel, length, extern, type)`.
    pub relocs: Vec<(u8, u32, u32, bool, u32, bool, u32)>,
    pub load_commands: Vec<u32>,
}

/// Parse a Mach-O 64 object produced by [`write_macho`].
pub fn parse_macho(b: &[u8]) -> Result<MachoSummary, String> {
    let rd32 = |o: usize| -> Result<u32, String> {
        b.get(o..o + 4)
            .map(|s| u32::from_le_bytes(s.try_into().unwrap()))
            .ok_or_else(|| "truncated".to_string())
    };
    let rd64 = |o: usize| -> Result<u64, String> {
        b.get(o..o + 8)
            .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
            .ok_or_else(|| "truncated".to_string())
    };
    let cstr = |s: &[u8]| {
        String::from_utf8_lossy(&s[..s.iter().position(|&c| c == 0).unwrap_or(s.len())]).to_string()
    };
    if rd32(0)? != MH_MAGIC_64 {
        return Err("bad magic".into());
    }
    let ncmds = rd32(16)? as usize;
    let mut off = 32;
    let mut sum = MachoSummary {
        cputype: rd32(4)?,
        filetype: rd32(12)?,
        sections: Vec::new(),
        symbols: Vec::new(),
        relocs: Vec::new(),
        load_commands: Vec::new(),
    };
    for _ in 0..ncmds {
        let cmd = rd32(off)?;
        let size = rd32(off + 4)? as usize;
        sum.load_commands.push(cmd);
        if cmd == LC_SEGMENT_64 {
            let nsects = rd32(off + 64)? as usize;
            for s in 0..nsects {
                let so = off + 72 + s * 80;
                let sect = cstr(&b[so..so + 16]);
                let seg = cstr(&b[so + 16..so + 32]);
                let addr = rd64(so + 32)?;
                let sz = rd64(so + 40)?;
                let reloff = rd32(so + 56)? as usize;
                let nreloc = rd32(so + 60)?;
                for k in 0..nreloc as usize {
                    let addr_r = rd32(reloff + 8 * k)?;
                    let info = rd32(reloff + 8 * k + 4)?;
                    sum.relocs.push((
                        (s + 1) as u8,
                        addr_r,
                        info & 0xFF_FFFF,
                        (info >> 24) & 1 == 1,
                        (info >> 25) & 3,
                        (info >> 27) & 1 == 1,
                        info >> 28,
                    ));
                }
                sum.sections
                    .push((seg, sect, addr, sz, rd32(so + 48)?, rd32(so + 52)?));
            }
        } else if cmd == LC_SYMTAB {
            let symoff = rd32(off + 8)? as usize;
            let nsyms = rd32(off + 12)? as usize;
            let stroff = rd32(off + 16)? as usize;
            for i in 0..nsyms {
                let e = symoff + 16 * i;
                let strx = rd32(e)? as usize;
                sum.symbols
                    .push((cstr(&b[stroff + strx..]), b[e + 4], b[e + 5], rd64(e + 8)?));
            }
        }
        off += size;
    }
    Ok(sum)
}
