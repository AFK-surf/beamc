//! Pure-Rust ELF64 relocatable object writer (`EM_X86_64` / `EM_AARCH64`).
//!
//! Sections: `.text`, `.rodata`, `.data.rel.ro` (absolute relocations stay out of
//! read-only memory so PIE links need no text relocations), `.rela.text`, `.rela.data.rel.ro`,
//! `.note.GNU-stack`, `.symtab`, `.strtab`, `.shstrtab`, and optional literal `.bss`.

use crate::obj_literals::{compress_object_metadata, LiteralStream};
use crate::obj_startup::{has_compact_exports, write_metadata_version};
use beamc_core::encode::{CompiledProgram, RelocKind, Relocation, SymSection};
use beamc_core::Target;

pub const EM_X86_64: u16 = 62;
pub const EM_AARCH64: u16 = 183;

pub(crate) const TEXT_ALIGN_LOG2: u32 = 6;
pub(crate) const TEXT_ALIGN: usize = 1 << TEXT_ALIGN_LOG2;

pub const R_X86_64_64: u32 = 1;
pub const R_X86_64_PC32: u32 = 2;
pub const R_X86_64_PLT32: u32 = 4;
pub const R_AARCH64_ABS64: u32 = 257;
pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
pub const R_AARCH64_CALL26: u32 = 283;

const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u64 = 1;
const SHF_ALLOC: u64 = 2;
const SHF_EXECINSTR: u64 = 4;
const SHF_INFO_LINK: u64 = 0x40;

const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STT_NOTYPE: u8 = 0;
const STT_OBJECT: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_SECTION: u8 = 3;

// Section header indices.
const SEC_TEXT: u16 = 1;
const SEC_RODATA: u16 = 2;
const SEC_RELRO: u16 = 3;
const SEC_RELA_TEXT: usize = 4;
const SEC_RELA_RELRO: usize = 5;
const SEC_NOTE: usize = 6;
const SEC_SYMTAB: usize = 7;
const SEC_STRTAB: usize = 8;
const SEC_SHSTRTAB: usize = 9;
const SEC_LITERAL_BSS: u16 = 10;
const NUM_SECTIONS: usize = 10;

struct StrTab {
    data: Vec<u8>,
}

impl StrTab {
    fn new() -> Self {
        StrTab { data: vec![0] }
    }
    fn add(&mut self, s: &str) -> u32 {
        let off = self.data.len() as u32;
        self.data.extend_from_slice(s.as_bytes());
        self.data.push(0);
        off
    }
}

struct Sym {
    name: u32,
    info: u8,
    shndx: u16,
    value: u64,
    size: u64,
}

fn sec_index(s: SymSection) -> u16 {
    match s {
        SymSection::Text => SEC_TEXT,
        SymSection::Rodata => SEC_RODATA,
        SymSection::Relro => SEC_RELRO,
        SymSection::Bss => SEC_LITERAL_BSS,
    }
}

pub(crate) fn reloc_type(target: Target, k: RelocKind) -> Result<u32, String> {
    match (target, k) {
        (Target::LinuxX86_64, RelocKind::X86PcRel32) => Ok(R_X86_64_PLT32),
        (Target::LinuxX86_64, RelocKind::Abs64) => Ok(R_X86_64_64),
        (Target::LinuxX86_64, RelocKind::X86Pc32) => Ok(R_X86_64_PC32),
        (Target::LinuxAArch64, RelocKind::AArch64Call26) => Ok(R_AARCH64_CALL26),
        (Target::LinuxAArch64, RelocKind::AArch64AdrpPage21) => Ok(R_AARCH64_ADR_PREL_PG_HI21),
        (Target::LinuxAArch64, RelocKind::AArch64AddLo12) => Ok(R_AARCH64_ADD_ABS_LO12_NC),
        (Target::LinuxAArch64, RelocKind::Abs64) => Ok(R_AARCH64_ABS64),
        _ => Err(format!(
            "relocation {k:?} not valid for ELF target {target:?}"
        )),
    }
}

fn align(buf: &mut Vec<u8>, a: usize) {
    while !buf.len().is_multiple_of(a) {
        buf.push(0);
    }
}

/// Keep the start and end of the compiled text at a fixed cache-line phase
/// so its length does not change the phase of following linked input sections.
pub(crate) fn pad_native_text(out: &mut Vec<u8>, text_len: usize, target: Target) -> Result<(), String> {
    let pad = text_len.next_multiple_of(TEXT_ALIGN) - text_len;
    if target == Target::LinuxX86_64 {
        out.resize(out.len() + pad, 0x90);
    } else {
        if !text_len.is_multiple_of(4) {
            return Err("AArch64 text length is not instruction-aligned".into());
        }
        for _ in 0..pad / 4 {
            out.extend_from_slice(&beamc_core::encode::aarch64::NOP.to_le_bytes());
        }
    }
    Ok(())
}

fn u16le(b: &mut Vec<u8>, v: u16) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn u32le(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}
fn u64le(b: &mut Vec<u8>, v: u64) {
    b.extend_from_slice(&v.to_le_bytes());
}

#[allow(clippy::too_many_arguments)]
fn shdr(
    out: &mut Vec<u8>,
    name: u32,
    ty: u32,
    flags: u64,
    off: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
) {
    u32le(out, name);
    u32le(out, ty);
    u64le(out, flags);
    u64le(out, 0);
    u64le(out, off);
    u64le(out, size);
    u32le(out, link);
    u32le(out, info);
    u64le(out, align);
    u64le(out, entsize);
}

/// Serialize a compiled program as an ELF64 relocatable object.
/// Symbol name -> index, with a fast non-cryptographic hash (Track 11B-2: SipHash over
/// ~100k symbol names was a tenth of `write_elf`; the map only serves lookups, so the
/// object does not depend on the hash).
type NameMap<'p> = crate::FastMap<&'p str, usize>;

/// Discard local debug names in the standalone link input. Keep every external
/// definition and every local symbol still named by a relocation, on either object format.
pub fn prune_executable_symbols(program: &mut CompiledProgram) {
    let local_count = program.symbols.iter().filter(|s| !s.global).count();
    if local_count == 0 {
        return;
    }
    let total_relocs = program.relocs.len() + program.relro_relocs.len();
    if local_count <= total_relocs {
        // Index only local symbols (typically much smaller than `relocs.len()`), then probe
        // relocations read-only so repeated runtime/global relocations never allocate or insert.
        let mut keep = vec![false; program.symbols.len()];
        let mut locals: crate::FastMap<&str, usize> =
            crate::FastMap::with_capacity_and_hasher(local_count, Default::default());
        let mut dups: Vec<(usize, usize)> = Vec::new();
        for (i, s) in program.symbols.iter().enumerate() {
            if s.global {
                keep[i] = true;
            } else if let Some(&first) = locals.get(s.name.as_str()) {
                dups.push((i, first));
            } else {
                locals.insert(s.name.as_str(), i);
            }
        }
        for r in program.relocs.iter().chain(&program.relro_relocs) {
            if let Some(&first) = locals.get(r.symbol.as_str()) {
                keep[first] = true;
            }
        }
        drop(locals);
        for (i, first) in dups {
            if keep[first] {
                keep[i] = true;
            }
        }
        let mut idx = 0usize;
        program.symbols.retain(|_| {
            let k = keep[idx];
            idx += 1;
            k
        });
    } else {
        let mut refs: crate::FastSet<&str> =
            crate::FastSet::with_capacity_and_hasher(total_relocs, Default::default());
        for r in program.relocs.iter().chain(&program.relro_relocs) {
            refs.insert(r.symbol.as_str());
        }
        program
            .symbols
            .retain(|s| s.global || refs.contains(s.name.as_str()));
    }
}

const DEFAULT_PAR_RELOC_THRESHOLD: usize = 16_384;
const DEFAULT_PAR_RELOC_MIN_CHUNK: usize = 2_048;

pub(crate) fn write_elf(p: &CompiledProgram) -> Result<Vec<u8>, String> {
    write_elf_with_par_config(
        p,
        DEFAULT_PAR_RELOC_THRESHOLD,
        crate::pipeline::worker_threads(),
        DEFAULT_PAR_RELOC_MIN_CHUNK,
    )
}

fn write_elf_with_par_config<'p>(
    p: &'p CompiledProgram,
    par_reloc_threshold: usize,
    threads: usize,
    min_chunk: usize,
) -> Result<Vec<u8>, String> {
    let machine = match p.target {
        Target::LinuxX86_64 => EM_X86_64,
        Target::LinuxAArch64 => EM_AARCH64,
        Target::MacOSAArch64 => return Err("ELF writer cannot emit macOS objects".into()),
    };
    let crate::obj_literals::CompressedMetadata {
        metadata,
        literal_stream,
        packed_pcln,
        shared_roots,
    } = compress_object_metadata(p);
    let stream = literal_stream.as_ref();
    let pcln = packed_pcln.as_ref();
    let stack = shared_roots.as_ref();
    let rodata_len = LiteralStream::rodata_len(stream, pcln, stack, p);
    let mut strtab = StrTab::new();
    strtab
        .data
        .reserve(p.symbols.iter().map(|d| d.name.len() + 1).sum::<usize>() + 4096);
    let mut syms: Vec<Sym> = Vec::with_capacity(4 + p.symbols.len() + p.symbols.len() / 4 + 64);
    syms.push(Sym {
        name: 0,
        info: 0,
        shndx: 0,
        value: 0,
        size: 0,
    });
    let has_literal_bss = p.literal_bss_size != 0;
    let sections = [SEC_TEXT, SEC_RODATA, SEC_RELRO, SEC_LITERAL_BSS];
    for &sec in &sections[..3 + usize::from(has_literal_bss)] {
        syms.push(Sym {
            name: 0,
            info: (STB_LOCAL << 4) | STT_SECTION,
            shndx: sec,
            value: 0,
            size: 0,
        });
    }
    let first_local = syms.len();
    // Name -> symbol index (first definition wins, as the former linear `find` did).
    // A hash map keeps `write_elf` O(symbols + relocations) instead of O(S × R); keys borrow
    // the names from `p` and the table is sized up front (Track 10B: no per-symbol `String`
    // clones, no rehashing).
    let mut names: NameMap<'p> = std::collections::HashMap::with_capacity_and_hasher(
        p.symbols.len() + p.symbols.len() / 4 + 64,
        Default::default(),
    );
    // Locals first, then globals.
    for pass_global in [false, true] {
        for d in &p.symbols {
            if d.global != pass_global {
                continue;
            }
            let ty = if d.is_func {
                STT_FUNC
            } else if d.section == SymSection::Text {
                STT_NOTYPE
            } else {
                STT_OBJECT
            };
            let bind = if d.global { STB_GLOBAL } else { STB_LOCAL };
            names.entry(d.name.as_str()).or_insert(syms.len());
            syms.push(Sym {
                name: strtab.add(&d.name),
                info: (bind << 4) | ty,
                shndx: sec_index(d.section),
                value: u64::from(LiteralStream::symbol_offset(stream, pcln, stack, d)),
                size: u64::from(if let Some(stack) = stack.filter(|_| d.name == beamc_core::abi::SYM_STACKMAP_TABLE) {
                    stack.symbol_size(d)
                } else {
                    pcln.map_or(d.size, |table| table.symbol_size(d))
                }),
            });
        }
    }
    let first_global = first_local + p.symbols.iter().filter(|d| !d.global).count();
    // Undefined symbols referenced by relocations.
    let lookup = |name: &'p str,
                  syms: &mut Vec<Sym>,
                  names: &mut NameMap<'p>,
                  strtab: &mut StrTab|
     -> usize {
        if let Some(i) = names.get(name) {
            return *i;
        }
        let i = syms.len();
        syms.push(Sym {
            name: strtab.add(name),
            info: (STB_GLOBAL << 4) | STT_NOTYPE,
            shndx: 0,
            value: 0,
            size: 0,
        });
        names.insert(name, i);
        i
    };
    let mut rela_text = Vec::with_capacity(p.relocs.len() * 24);
    let mut rela_relro = Vec::with_capacity(p.relro_relocs.len() * 24);
    let emit = |out: &mut Vec<u8>, r: &Relocation, sym: usize, ty: u32| {
        u64le(out, r.offset as u64);
        u64le(out, ((sym as u64) << 32) | ty as u64);
        u64le(out, r.addend as u64);
    };
    if threads > 1 && p.relocs.len() >= par_reloc_threshold {
        // Resolve defined relocation targets in parallel across chunks (read-only `names` map).
        // Any undefined symbol (e.g. runtime helpers) is recorded as `(local_idx, reloc_idx)`
        // and patched in exact input order so `.symtab` and `.rela.text` stay byte-identical.
        let chunk_len = (p.relocs.len() / (threads * 4)).max(min_chunk.max(1));
        let chunks: Vec<(usize, &[Relocation])> = p
            .relocs
            .chunks(chunk_len)
            .enumerate()
            .map(|(ci, sl)| (ci * chunk_len, sl))
            .collect();
        let target = p.target;
        let names_ref = &names;
        struct RelaChunk {
            buf: Vec<u8>,
            undefs: Vec<(usize, usize)>,
        }
        let encoded_chunks: Vec<Result<RelaChunk, String>> =
            crate::pipeline::par_map_with_threads(&chunks, threads, |_, &(base, slice)| {
                let mut buf = Vec::with_capacity(slice.len() * 24);
                let mut undefs: Vec<(usize, usize)> = Vec::new();
                for (j, r) in slice.iter().enumerate() {
                    let ty = reloc_type(target, r.kind)?;
                    let sym = match names_ref.get(r.symbol.as_str()) {
                        Some(&s) => s,
                        None => {
                            undefs.push((j, base + j));
                            0
                        }
                    };
                    emit(&mut buf, r, sym, ty);
                }
                Ok(RelaChunk { buf, undefs })
            });
        for chunk_res in encoded_chunks {
            let RelaChunk { mut buf, undefs } = chunk_res?;
            for (local_j, global_i) in undefs {
                let r = &p.relocs[global_i];
                let s = lookup(&r.symbol, &mut syms, &mut names, &mut strtab);
                let ty = reloc_type(p.target, r.kind)?;
                let info = ((s as u64) << 32) | ty as u64;
                let off = local_j * 24 + 8;
                buf[off..off + 8].copy_from_slice(&info.to_le_bytes());
            }
            rela_text.extend_from_slice(&buf);
        }
    } else {
        for r in &p.relocs {
            let s = lookup(&r.symbol, &mut syms, &mut names, &mut strtab);
            emit(&mut rela_text, r, s, reloc_type(p.target, r.kind)?);
        }
    }
    for r in &p.relro_relocs {
        let s = lookup(&r.symbol, &mut syms, &mut names, &mut strtab);
        emit(&mut rela_relro, r, s, reloc_type(p.target, r.kind)?);
    }
    let mut symtab = Vec::with_capacity(syms.len() * 24);
    for s in &syms {
        u32le(&mut symtab, s.name);
        symtab.push(s.info);
        symtab.push(0);
        u16le(&mut symtab, s.shndx);
        u64le(&mut symtab, s.value);
        u64le(&mut symtab, s.size);
    }
    let mut shstr = StrTab::new();
    let n_text = shstr.add(".text");
    let n_rodata = shstr.add(".rodata");
    let n_relro = shstr.add(".data.rel.ro");
    let n_rela_text = shstr.add(".rela.text");
    let n_rela_relro = shstr.add(".rela.data.rel.ro");
    let n_note = shstr.add(".note.GNU-stack");
    let n_symtab = shstr.add(".symtab");
    let n_strtab = shstr.add(".strtab");
    let n_shstrtab = shstr.add(".shstrtab");
    let n_literal_bss = has_literal_bss.then(|| shstr.add(".bss.beamc_literals"));

    // One allocation for the whole object (no doubling copies of a 50+ MB `.text`).
    let cap = 64
        + p.text.len()
        + rodata_len
        + p.relro.len()
        + rela_text.len()
        + rela_relro.len()
        + symtab.len()
        + strtab.data.len()
        + shstr.data.len()
        + 64 * 16
        + 64;
    let mut out = Vec::with_capacity(cap);
    out.resize(64, 0u8);
    align(&mut out, TEXT_ALIGN);
    let off_text = out.len();
    out.extend_from_slice(&p.text);
    pad_native_text(&mut out, p.text.len(), p.target)?;
    let text_len = out.len() - off_text;
    align(&mut out, 8);
    let off_rodata = out.len();
    LiteralStream::write_rodata(stream, pcln, stack, &p.rodata, &mut out);
    align(&mut out, 8);
    let off_relro = out.len();
    LiteralStream::write_relro(stream, &p.relro, &mut out);
    let compact_metadata = metadata.is_some()
        && (has_compact_exports(p) || stream.is_some_and(LiteralStream::uses_literal_columns));
    write_metadata_version(
        metadata,
        pcln,
        stack,
        compact_metadata,
        &mut out[off_relro..],
    );
    align(&mut out, 8);
    let off_rela_text = out.len();
    out.extend_from_slice(&rela_text);
    let off_rela_relro = out.len();
    out.extend_from_slice(&rela_relro);
    let off_symtab = out.len();
    out.extend_from_slice(&symtab);
    let off_strtab = out.len();
    out.extend_from_slice(&strtab.data);
    let off_shstr = out.len();
    out.extend_from_slice(&shstr.data);
    align(&mut out, 8);
    let off_sh = out.len();

    let mut sh = Vec::new();
    shdr(&mut sh, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    shdr(
        &mut sh,
        n_text,
        SHT_PROGBITS,
        SHF_ALLOC | SHF_EXECINSTR,
        off_text as u64,
        text_len as u64,
        0,
        0,
        TEXT_ALIGN as u64,
        0,
    );
    shdr(
        &mut sh,
        n_rodata,
        SHT_PROGBITS,
        SHF_ALLOC,
        off_rodata as u64,
        rodata_len as u64,
        0,
        0,
        8,
        0,
    );
    shdr(
        &mut sh,
        n_relro,
        SHT_PROGBITS,
        SHF_ALLOC | SHF_WRITE,
        off_relro as u64,
        p.relro.len() as u64,
        0,
        0,
        8,
        0,
    );
    shdr(
        &mut sh,
        n_rela_text,
        SHT_RELA,
        SHF_INFO_LINK,
        off_rela_text as u64,
        rela_text.len() as u64,
        SEC_SYMTAB as u32,
        SEC_TEXT as u32,
        8,
        24,
    );
    shdr(
        &mut sh,
        n_rela_relro,
        SHT_RELA,
        SHF_INFO_LINK,
        off_rela_relro as u64,
        rela_relro.len() as u64,
        SEC_SYMTAB as u32,
        SEC_RELRO as u32,
        8,
        24,
    );
    shdr(
        &mut sh,
        n_note,
        SHT_PROGBITS,
        0,
        off_shstr as u64,
        0,
        0,
        0,
        1,
        0,
    );
    shdr(
        &mut sh,
        n_symtab,
        SHT_SYMTAB,
        0,
        off_symtab as u64,
        symtab.len() as u64,
        SEC_STRTAB as u32,
        first_global as u32,
        8,
        24,
    );
    shdr(
        &mut sh,
        n_strtab,
        SHT_STRTAB,
        0,
        off_strtab as u64,
        strtab.data.len() as u64,
        0,
        0,
        1,
        0,
    );
    shdr(
        &mut sh,
        n_shstrtab,
        SHT_STRTAB,
        0,
        off_shstr as u64,
        shstr.data.len() as u64,
        0,
        0,
        1,
        0,
    );
    if let Some(name) = n_literal_bss {
        shdr(
            &mut sh,
            name,
            SHT_NOBITS,
            SHF_ALLOC | SHF_WRITE,
            off_sh as u64,
            u64::from(p.literal_bss_size),
            0,
            0,
            8,
            0,
        );
    }
    let num_sections = NUM_SECTIONS + usize::from(has_literal_bss);
    debug_assert_eq!(sh.len(), num_sections * 64);
    let _ = (SEC_RELA_TEXT, SEC_RELA_RELRO, SEC_NOTE);
    out.extend_from_slice(&sh);

    // ELF header.
    let mut h = Vec::with_capacity(64);
    h.extend_from_slice(&[0x7F, b'E', b'L', b'F', 2, 1, 1, 0]);
    h.extend_from_slice(&[0u8; 8]);
    u16le(&mut h, 1); // ET_REL
    u16le(&mut h, machine);
    u32le(&mut h, 1);
    u64le(&mut h, 0); // e_entry
    u64le(&mut h, 0); // e_phoff
    u64le(&mut h, off_sh as u64);
    u32le(&mut h, 0); // e_flags
    u16le(&mut h, 64);
    u16le(&mut h, 0);
    u16le(&mut h, 0);
    u16le(&mut h, 64);
    u16le(&mut h, num_sections as u16);
    u16le(&mut h, SEC_SHSTRTAB as u16);
    out[..64].copy_from_slice(&h);
    Ok(out)
}

/// Minimal ELF64 reader used by tests and tooling: returns `(name, bytes)` of a section.
pub fn read_section(obj: &[u8], want: &str) -> Option<Vec<u8>> {
    if obj.len() < 64 || &obj[..4] != b"\x7FELF" {
        return None;
    }
    let rd16 = |o: usize| u16::from_le_bytes([obj[o], obj[o + 1]]) as usize;
    let rd32 = |o: usize| u32::from_le_bytes(obj[o..o + 4].try_into().unwrap()) as usize;
    let rd64 = |o: usize| u64::from_le_bytes(obj[o..o + 8].try_into().unwrap()) as usize;
    let shoff = rd64(0x28);
    let shnum = rd16(0x3C);
    let shstrndx = rd16(0x3E);
    let str_off = rd64(shoff + shstrndx * 64 + 0x18);
    for i in 0..shnum {
        let base = shoff + i * 64;
        let name_off = rd32(base);
        let mut end = str_off + name_off;
        while obj[end] != 0 {
            end += 1;
        }
        if &obj[str_off + name_off..end] == want.as_bytes() {
            let off = rd64(base + 0x18);
            let size = rd64(base + 0x20);
            return Some(obj[off..off + size].to_vec());
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::encode::DefinedSymbol;

    #[test]
    fn parallel_rela_text_matches_sequential_with_duplicate_undefs() {
        let mut symbols = Vec::new();
        for i in 0..32u32 {
            symbols.push(DefinedSymbol {
                name: format!("fn_def_{i}"),
                section: SymSection::Text,
                offset: i * 16,
                size: 16,
                global: i % 2 == 0,
                is_func: true,
            });
        }
        // Interleave defined symbols, unique undefined symbols, and repeated undefined symbols
        // across multiple chunks so both symbol-table insertion order and `.rela.text` patching
        // are exercised under parallel execution.
        let mut relocs = Vec::new();
        for i in 0..96u32 {
            let symbol = match i % 5 {
                0 => format!("fn_def_{}", i % 32),
                1 => "beamrt_shared_undef_a".to_string(),
                2 => format!("beamrt_undef_{}", i % 7),
                3 => "beamrt_shared_undef_b".to_string(),
                _ => "beamrt_shared_undef_a".to_string(),
            };
            relocs.push(Relocation {
                offset: i * 4,
                kind: if i % 3 == 0 {
                    RelocKind::X86PcRel32
                } else {
                    RelocKind::X86Pc32
                },
                symbol,
                addend: -4,
            });
        }
        let prog = CompiledProgram {
            target: Target::LinuxX86_64,
            text: vec![0x90; 512],
            rodata: Vec::new(),
            relro: Vec::new(),
            relocs,
            relro_relocs: vec![Relocation {
                offset: 0,
                kind: RelocKind::Abs64,
                symbol: "beamrt_relro_undef".to_string(),
                addend: 0,
            }],
            symbols,
            stack_maps: Vec::new(),
            pcln: Vec::new(),
            funcs: Vec::new(),
            atom_table: Vec::new(),
            reflection_atoms: Vec::new(),
            reds_sites: Vec::new(),
            step_addrs: Vec::new(),
            safepoint_rets: Vec::new(),
            literal_bss_size: 0,
        };
        let seq =
            write_elf_with_par_config(&prog, usize::MAX, 1, DEFAULT_PAR_RELOC_MIN_CHUNK)
                .expect("seq elf");
        let par = write_elf_with_par_config(&prog, 1, 4, 8).expect("par elf");
        assert_eq!(seq, par, "parallel .rela.text must be byte-identical to sequential");
    }

    #[test]
    fn prune_executable_symbols_handles_dups_global_shadow_and_fallback() {
        let mk_sym = |name: &str, offset: u32, global: bool| DefinedSymbol {
            name: name.to_string(),
            section: SymSection::Text,
            offset,
            size: 4,
            global,
            is_func: true,
        };
        let mk_reloc = |symbol: &str| Relocation {
            offset: 0,
            kind: RelocKind::X86PcRel32,
            symbol: symbol.to_string(),
            addend: -4,
        };
        struct Case<'a> {
            label: &'a str,
            symbols: Vec<DefinedSymbol>,
            relocs: Vec<Relocation>,
            relro_relocs: Vec<Relocation>,
            expected: Vec<(&'a str, u32, bool)>,
        }
        let cases = [
            Case {
                // local_count (5) <= total_relocs (6): exercises `locals` + `dups` + global shadow.
                label: "local_index_dups_and_global_shadow",
                symbols: vec![
                    mk_sym("dup_used", 0, false),
                    mk_sym("dup_used", 4, false),
                    mk_sym("dup_dead", 8, false),
                    mk_sym("dup_dead", 12, false),
                    mk_sym("shared", 16, true),
                    mk_sym("shared", 20, false),
                    mk_sym("glob_only", 24, true),
                ],
                relocs: vec![
                    mk_reloc("dup_used"),
                    mk_reloc("ext_a"),
                    mk_reloc("ext_b"),
                    mk_reloc("ext_c"),
                    mk_reloc("ext_d"),
                ],
                relro_relocs: vec![mk_reloc("shared")],
                expected: vec![
                    ("dup_used", 0, false),
                    ("dup_used", 4, false),
                    ("shared", 16, true),
                    ("shared", 20, false),
                    ("glob_only", 24, true),
                ],
            },
            Case {
                // local_count (2) <= total_relocs (2): global with same name kept, unreferenced local dropped.
                label: "global_shadow_unreferenced_local_dropped",
                symbols: vec![
                    mk_sym("shadow", 0, true),
                    mk_sym("shadow", 4, false),
                    mk_sym("dead_local", 8, false),
                ],
                relocs: vec![mk_reloc("ext_a"), mk_reloc("ext_b")],
                relro_relocs: vec![],
                expected: vec![("shadow", 0, true)],
            },
            Case {
                // local_count (5) > total_relocs (2): exercises the `FastSet` fallback branch.
                label: "fallback_when_locals_exceed_relocs",
                symbols: vec![
                    mk_sym("dup_used", 0, false),
                    mk_sym("dup_used", 4, false),
                    mk_sym("relro_used", 8, false),
                    mk_sym("dead_a", 12, false),
                    mk_sym("dead_b", 16, false),
                    mk_sym("glob", 20, true),
                ],
                relocs: vec![mk_reloc("dup_used")],
                relro_relocs: vec![mk_reloc("relro_used")],
                expected: vec![
                    ("dup_used", 0, false),
                    ("dup_used", 4, false),
                    ("relro_used", 8, false),
                    ("glob", 20, true),
                ],
            },
        ];

        for c in cases {
            let mut prog = CompiledProgram {
                target: Target::LinuxX86_64,
                text: vec![0x90; 64],
                rodata: Vec::new(),
                relro: Vec::new(),
                relocs: c.relocs,
                relro_relocs: c.relro_relocs,
                symbols: c.symbols,
                stack_maps: Vec::new(),
                pcln: Vec::new(),
                funcs: Vec::new(),
                atom_table: Vec::new(),
                reflection_atoms: Vec::new(),
                reds_sites: Vec::new(),
                step_addrs: Vec::new(),
                safepoint_rets: Vec::new(),
                literal_bss_size: 0,
            };
            prune_executable_symbols(&mut prog);
            let got: Vec<(&str, u32, bool)> = prog
                .symbols
                .iter()
                .map(|s| (s.name.as_str(), s.offset, s.global))
                .collect();
            assert_eq!(got, c.expected, "case `{}` mismatch", c.label);
        }
    }
}
