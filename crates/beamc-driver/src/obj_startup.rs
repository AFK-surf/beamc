//! Pack standalone metadata before serializing the object.

use std::io::Write;
use std::mem::{offset_of, size_of};
use std::ops::Range;

use beamc_core::abi::{SYM_ATOM_TABLE, SYM_EXPORT_TABLE, SYM_PRIM_TABLE};
use beamc_core::abi_names::tables::{
    AtomTableEntry, CodeExportEntry, CompactExportEntry, CompactExportHeader, CompactExportModule,
    ModuleReflectionEntry, PackedAtomHeader, PackedPrimHeader, PrimTableEntry, ReflectionBlock,
    TableHeader, CODE_EXPORT_COMPACT_ENTRIES, CODE_EXPORT_FLAGS, CODE_EXPORT_PACKED_REFLECTION,
    CODE_EXPORT_REFLECTION, COMPACT_EXPORT_BLOCK_BYTES, COMPACT_EXPORT_DEFLATED_ENTRIES,
    PACKED_ATOMS, PACKED_ATOMS_DEFLATED_DIR, PACKED_PRIM_BLOCK_BYTES, PACKED_PRIM_TABLE,
    PROGRAM_DESC_MAGIC_COMPACT_METADATA, PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS,
    PROGRAM_DESC_MAGIC_DELTA_PCLN, REFLECTION_BLOCK_BYTES, REFLECTION_RAW_BLOCK,
};
use beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_MASK;
use beamc_core::encode::{CompiledProgram, DefinedSymbol, SymSection};
use flate2::{write::ZlibEncoder, Compression};

use crate::obj_pcln::PackedPcln;
use crate::obj_stackmap::SharedStackRoots;

const MIN_SAVING: usize = 1024;

pub(crate) fn write_metadata_version(
    descriptor: Option<usize>,
    pcln: Option<&PackedPcln>,
    stack: Option<&SharedStackRoots>,
    compact_metadata: bool,
    relro: &mut [u8],
) {
    let Some(offset) = descriptor else { return };
    // The version rewrites below replace the whole magic: keep its feature flags.
    let magic = |relro: &[u8]| u64::from_le_bytes(relro[offset..offset + 8].try_into().unwrap());
    let flags = magic(relro) & PROGRAM_DESC_FLAG_MASK;
    write_version(offset, pcln, stack, compact_metadata, relro);
    let versioned = magic(relro) | flags;
    relro[offset..offset + 8].copy_from_slice(&versioned.to_le_bytes());
}

fn write_version(
    offset: usize,
    pcln: Option<&PackedPcln>,
    stack: Option<&SharedStackRoots>,
    compact_metadata: bool,
    relro: &mut [u8],
) {
    if stack.is_some_and(SharedStackRoots::is_compact) {
        relro[offset..offset + 8]
            .copy_from_slice(&PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS.to_le_bytes());
    } else if compact_metadata {
        relro[offset..offset + 8]
            .copy_from_slice(&PROGRAM_DESC_MAGIC_COMPACT_METADATA.to_le_bytes());
    } else if pcln.is_some_and(|table| table.has_delta_blocks) {
        relro[offset..offset + 8].copy_from_slice(&PROGRAM_DESC_MAGIC_DELTA_PCLN.to_le_bytes());
    } else if let Some(table) = stack {
        table.write_descriptor_version(offset, relro);
    }
}

pub(crate) fn compress(program: &mut CompiledProgram) -> bool {
    let reflection = pack_reflection(program).is_some();
    let atoms = pack_atoms(program).is_some();
    let exports = pack_exports(program).is_some();
    let prims = pack_prims(program).is_some();
    reflection || atoms || exports || prims
}

fn symbol<'a>(program: &'a CompiledProgram, name: &str) -> Option<&'a DefinedSymbol> {
    program
        .symbols
        .iter()
        .find(|s| s.name == name && s.section == SymSection::Rodata)
}

fn word(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(at..)?.first_chunk()?))
}

pub(crate) fn deflate(input: &[u8]) -> Option<Vec<u8>> {
    deflate_level(input, Compression::default())
}

fn deflate_level(input: &[u8], level: Compression) -> Option<Vec<u8>> {
    let mut encoder = ZlibEncoder::new(Vec::new(), level);
    encoder.write_all(input).ok()?;
    encoder.finish().ok()
}

pub(crate) fn pack_chunks_par(chunks: &[&[u8]]) -> Option<(Vec<ReflectionBlock>, Vec<u8>)> {
    let deflated: Vec<Option<Vec<u8>>> = crate::pipeline::par_map(chunks, |_, &chunk| deflate(chunk));
    let mut blocks = Vec::with_capacity(chunks.len());
    let mut payload = Vec::new();
    for (&chunk, packed) in chunks.iter().zip(deflated) {
        let offset = u32::try_from(payload.len()).ok()?;
        let raw_len = u32::try_from(chunk.len()).ok()?;
        let packed = packed?;
        let len = if packed.len() < chunk.len() {
            payload.extend_from_slice(&packed);
            u32::try_from(packed.len()).ok()?
        } else {
            payload.extend_from_slice(chunk);
            raw_len | REFLECTION_RAW_BLOCK
        };
        blocks.push(ReflectionBlock {
            raw_len,
            offset,
            len,
        });
    }
    Some((blocks, payload))
}

fn pack_blocks_fixed(raw: &[u8], block_bytes: usize) -> Option<(Vec<ReflectionBlock>, Vec<u8>)> {
    let chunks: Vec<&[u8]> = raw.chunks(block_bytes).collect();
    pack_chunks_par(&chunks)
}

fn replace(program: &mut CompiledProgram, range: Range<usize>, mut bytes: Vec<u8>) -> Option<u32> {
    let size = u32::try_from(bytes.len()).ok()?;
    let aligned = bytes.len().next_multiple_of(8);
    let saved = range.len().checked_sub(aligned)?;
    if saved < MIN_SAVING || range.end > program.rodata.len() {
        return None;
    }
    // These payloads have no relocations or separately named symbols inside.
    if program.symbols.iter().any(|s| {
        s.section == SymSection::Rodata
            && (range.start + 1..range.end).contains(&(s.offset as usize))
    }) {
        return None;
    }
    for s in &mut program.symbols {
        if s.section == SymSection::Rodata && s.offset as usize >= range.end {
            s.offset -= saved as u32;
        }
    }
    bytes.resize(aligned, 0);
    program.rodata.splice(range, bytes);
    Some(size)
}

pub(crate) fn leb128(mut value: u32, out: &mut Vec<u8>) {
    while value >= 128 {
        out.push(value as u8 | 128);
        value >>= 7;
    }
    out.push(value as u8);
}

fn pack_atoms(program: &mut CompiledProgram) -> Option<()> {
    let atom = symbol(program, SYM_ATOM_TABLE)?;
    let start = atom.offset as usize;
    let end = start + atom.size as usize;
    let source = program.rodata.get(start..end)?;
    let count = word(source, offset_of!(TableHeader, count))?;
    if word(source, offset_of!(TableHeader, extra))? != 0 || source.len() < 4096 {
        return None;
    }
    let dir_end = size_of::<TableHeader>() + count as usize * size_of::<AtomTableEntry>();
    let rows = source.get(size_of::<TableHeader>()..dir_end)?;
    let names = source.get(dir_end..)?;
    let entries: Vec<_> = rows
        .as_chunks::<{ size_of::<AtomTableEntry>() }>()
        .0
        .iter()
        .map(|row| {
            let start = word(row, offset_of!(AtomTableEntry, offset))? as usize;
            let len = word(row, offset_of!(AtomTableEntry, len))? as usize;
            names.get(start..start + len)
        })
        .collect::<Option<_>>()?;

    let mut owner: Vec<_> = (0..entries.len()).map(|i| (i, 0usize)).collect();
    let mut roots: Vec<_> = (0..entries.len()).collect();
    // Prefixes are next to their containing strings in reverse lexicographic order.
    roots.sort_unstable_by(|&a, &b| entries[b].cmp(entries[a]));
    share_names(&mut roots, &entries, &mut owner, false);
    roots.sort_unstable_by(|&a, &b| entries[b].iter().rev().cmp(entries[a].iter().rev()));
    share_names(&mut roots, &entries, &mut owner, true);

    let mut offsets = vec![0; entries.len()];
    let mut pool = Vec::new();
    for (index, &name) in entries.iter().enumerate() {
        if owner[index].0 == index {
            offsets[index] = pool.len();
            pool.extend_from_slice(name);
        }
    }
    let mut directory = Vec::with_capacity(entries.len());
    for (index, &name) in entries.iter().enumerate() {
        let (parent, offset) = owner[index];
        let len = u32::try_from(name.len()).ok()?.checked_mul(2)?;
        if parent == index {
            leb128(len, &mut directory);
        } else {
            let (root, within) = owner[parent];
            leb128(len | 1, &mut directory);
            leb128(
                u32::try_from(offsets[root] + within + offset).ok()?,
                &mut directory,
            );
        }
    }
    let mut bytes = Vec::new();
    let deflated_dir = (directory.len() >= 1024)
        .then(|| deflate(&directory))
        .flatten()
        .filter(|comp| comp.len() + 4 + 256 < directory.len());
    if let Some(comp) = deflated_dir {
        TableHeader {
            count,
            extra: PACKED_ATOMS_DEFLATED_DIR,
        }
        .write_to(&mut bytes);
        PackedAtomHeader {
            directory_len: u32::try_from(comp.len()).ok()?,
            name_bytes: u32::try_from(pool.len()).ok()?,
        }
        .write_to(&mut bytes);
        bytes.extend_from_slice(&u32::try_from(directory.len()).ok()?.to_le_bytes());
        bytes.extend_from_slice(&comp);
        bytes.extend_from_slice(&pool);
    } else {
        TableHeader {
            count,
            extra: PACKED_ATOMS,
        }
        .write_to(&mut bytes);
        PackedAtomHeader {
            directory_len: u32::try_from(directory.len()).ok()?,
            name_bytes: u32::try_from(pool.len()).ok()?,
        }
        .write_to(&mut bytes);
        bytes.extend_from_slice(&directory);
        bytes.extend_from_slice(&pool);
    }

    let size = replace(program, start..end.next_multiple_of(8), bytes)?;
    let atom = program
        .symbols
        .iter_mut()
        .find(|s| s.name == SYM_ATOM_TABLE && s.section == SymSection::Rodata)?;
    atom.size = size;
    Some(())
}

fn share_names(
    roots: &mut Vec<usize>,
    names: &[&[u8]],
    owner: &mut [(usize, usize)],
    suffix: bool,
) {
    let mut last = None;
    roots.retain(|&index| {
        let name = names[index];
        if let Some(parent) = last {
            let prior: &[u8] = names[parent];
            if suffix && prior.ends_with(name) {
                owner[index] = (parent, prior.len() - name.len());
                return false;
            }
            if !suffix && prior.starts_with(name) {
                owner[index] = (parent, 0);
                return false;
            }
        }
        last = Some(index);
        true
    });
}

fn pack_reflection(program: &mut CompiledProgram) -> Option<()> {
    let rodata = &program.rodata;
    let export = symbol(program, SYM_EXPORT_TABLE)?.offset as usize;
    let marker = export + offset_of!(TableHeader, extra);
    let extra = word(rodata, marker)?;
    if extra & (CODE_EXPORT_REFLECTION | CODE_EXPORT_PACKED_REFLECTION) != CODE_EXPORT_REFLECTION {
        return None;
    }
    let table = export + (extra & !CODE_EXPORT_FLAGS) as usize;
    let count = word(rodata, table + offset_of!(TableHeader, count))? as usize;
    let len_word = table + offset_of!(TableHeader, extra);
    let raw_len = word(rodata, len_word)? as usize;
    let entries = table + size_of::<TableHeader>();
    let start = entries + count * size_of::<ModuleReflectionEntry>();
    let end = start.checked_add(raw_len)?;
    let raw = rodata.get(start..end)?;
    if raw.len() < 4096 {
        return None;
    }

    let (blocks, mut payload) = pack_blocks_fixed(raw, REFLECTION_BLOCK_BYTES)?;
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&u32::try_from(blocks.len()).ok()?.to_le_bytes());
    for block in blocks {
        block.write_to(&mut bytes);
    }
    bytes.append(&mut payload);
    let end = end.next_multiple_of(8).min(rodata.len());
    let size = replace(program, start..end, bytes)?;
    program.rodata[len_word..len_word + 4].copy_from_slice(&size.to_le_bytes());
    program.rodata[marker..marker + 4]
        .copy_from_slice(&(extra | CODE_EXPORT_PACKED_REFLECTION).to_le_bytes());
    Some(())
}

pub(crate) fn has_compact_exports(program: &CompiledProgram) -> bool {
    symbol(program, SYM_EXPORT_TABLE)
        .and_then(|s| {
            word(
                &program.rodata,
                s.offset as usize + offset_of!(TableHeader, extra),
            )
        })
        .is_some_and(|extra| extra & CODE_EXPORT_COMPACT_ENTRIES != 0)
}

fn pack_exports(program: &mut CompiledProgram) -> Option<()> {
    let index = program
        .symbols
        .iter()
        .position(|s| s.name == SYM_EXPORT_TABLE && s.section == SymSection::Rodata)?;
    let export = &program.symbols[index];
    let start = export.offset as usize;
    let end = start.checked_add(export.size as usize)?;
    let source = program.rodata.get(start..end)?;
    let count = word(source, offset_of!(TableHeader, count))?;
    let extra = word(source, offset_of!(TableHeader, extra))?;
    if extra & (CODE_EXPORT_REFLECTION | CODE_EXPORT_COMPACT_ENTRIES) != CODE_EXPORT_REFLECTION {
        return None;
    }
    let rows = source.get(size_of::<TableHeader>()..)?;
    if rows.len() != (count as usize).checked_mul(size_of::<CodeExportEntry>())?
        || source.len() > (extra & !CODE_EXPORT_FLAGS) as usize
    {
        return None;
    }
    let mut modules = Vec::new();
    let mut entries = Vec::new();
    let mut previous = None;
    let (rows, _) = rows.as_chunks::<{ size_of::<CodeExportEntry>() }>();
    for (first, row) in rows.iter().enumerate() {
        // Standalone executables need only the BEAM entry point. Keep the
        // original format for a caller that requested C ABI exports.
        if word(row, offset_of!(CodeExportEntry, cabi))? != 0 {
            return None;
        }
        let mod_atom = word(row, offset_of!(CodeExportEntry, mod_atom))?;
        let fun_atom = word(row, offset_of!(CodeExportEntry, fun_atom))?;
        let arity = word(row, offset_of!(CodeExportEntry, arity))?;
        let packed_key = CompactExportEntry::pack_key(fun_atom, arity)?;
        if previous.is_some_and(|key| key >= (mod_atom, packed_key)) {
            return None;
        }
        if previous.is_none_or(|(module, _)| module != mod_atom) {
            modules.push(CompactExportModule {
                mod_atom,
                first: first as u32,
            });
        }
        entries.push(CompactExportEntry {
            packed_key,
            xentry: word(row, offset_of!(CodeExportEntry, xentry))?,
        });
        previous = Some((mod_atom, packed_key));
    }
    let mut raw_entries = Vec::with_capacity(entries.len() * size_of::<CompactExportEntry>());
    for entry in entries {
        entry.write_to(&mut raw_entries);
    }
    let deflated_entries = (raw_entries.len() >= 4096)
        .then(|| {
            let (blocks, mut payload) = pack_blocks_fixed(&raw_entries, COMPACT_EXPORT_BLOCK_BYTES)?;
            let mut buf = Vec::with_capacity(4 + blocks.len() * size_of::<ReflectionBlock>() + payload.len());
            buf.extend_from_slice(&u32::try_from(blocks.len()).ok()?.to_le_bytes());
            for b in blocks {
                b.write_to(&mut buf);
            }
            buf.append(&mut payload);
            (buf.len().next_multiple_of(8) + MIN_SAVING < raw_entries.len()).then_some(buf)
        })
        .flatten();
    let (reserved, entries_payload) = match deflated_entries {
        Some(buf) => (COMPACT_EXPORT_DEFLATED_ENTRIES, buf),
        None => (0, raw_entries),
    };
    let unaligned_size = size_of::<TableHeader>()
        + size_of::<CompactExportHeader>()
        + modules.len() * size_of::<CompactExportModule>()
        + entries_payload.len();
    let aligned_size = unaligned_size.next_multiple_of(8);
    let saved = u32::try_from(source.len().checked_sub(aligned_size)?).ok()?;
    let displacement = (extra & !CODE_EXPORT_FLAGS).checked_sub(saved)?;
    let mut bytes = Vec::with_capacity(aligned_size);
    TableHeader {
        count,
        extra: (extra & CODE_EXPORT_FLAGS) | displacement | CODE_EXPORT_COMPACT_ENTRIES,
    }
    .write_to(&mut bytes);
    CompactExportHeader {
        module_count: modules.len() as u32,
        reserved,
    }
    .write_to(&mut bytes);
    for module in modules {
        module.write_to(&mut bytes);
    }
    bytes.extend_from_slice(&entries_payload);
    program.symbols[index].size = replace(program, start..end, bytes)?;
    Some(())
}

fn pack_prims(program: &mut CompiledProgram) -> Option<()> {
    let index = program
        .symbols
        .iter()
        .position(|s| s.name == SYM_PRIM_TABLE && s.section == SymSection::Rodata)?;
    let prim = &program.symbols[index];
    let start = prim.offset as usize;
    let end = start.checked_add(prim.size as usize)?;
    let source = program.rodata.get(start..end)?;
    let count = word(source, offset_of!(TableHeader, count))?;
    let extra = word(source, offset_of!(TableHeader, extra))?;
    if extra != 0 || count == 0 || source.len() < 4096 {
        return None;
    }
    let entries_len = (count as usize).checked_mul(size_of::<PrimTableEntry>())?;
    let entries_end = size_of::<TableHeader>().checked_add(entries_len)?;
    let entries_raw = source.get(size_of::<TableHeader>()..entries_end)?;
    let blob_raw = source.get(entries_end..)?;

    let (entry_recs, entry_payload) = pack_blocks_fixed(entries_raw, PACKED_PRIM_BLOCK_BYTES)?;

    // Partition `blob_raw` into ~16 KiB chunks aligned to descriptor payload boundaries so no
    // `PrimOp` payload ever straddles two blocks.
    let mut blob_starts = Vec::new();
    let mut blob_recs = Vec::new();
    let mut blob_payload = Vec::new();
    if !blob_raw.is_empty() {
        let mut offsets: Vec<usize> = entries_raw
            .as_chunks::<{ size_of::<PrimTableEntry>() }>()
            .0
            .iter()
            .filter_map(|row| {
                let off = word(row, offset_of!(PrimTableEntry, payload_offset))? as usize;
                (off < blob_raw.len()).then_some(off)
            })
            .collect();
        offsets.push(0);
        offsets.sort_unstable();
        offsets.dedup();
        let mut chunk_slices: Vec<&[u8]> = Vec::new();
        let mut chunk_start = 0usize;
        let mut last_off = 0usize;
        for &off in &offsets {
            if off > chunk_start && off - chunk_start > PACKED_PRIM_BLOCK_BYTES && last_off > chunk_start {
                chunk_slices.push(&blob_raw[chunk_start..last_off]);
                blob_starts.push(u32::try_from(chunk_start).ok()?);
                chunk_start = last_off;
            }
            last_off = off;
        }
        if chunk_start < blob_raw.len() {
            chunk_slices.push(&blob_raw[chunk_start..]);
            blob_starts.push(u32::try_from(chunk_start).ok()?);
        }
        (blob_recs, blob_payload) = pack_chunks_par(&chunk_slices)?;
    }

    let mut bytes = Vec::new();
    TableHeader {
        count,
        extra: PACKED_PRIM_TABLE,
    }
    .write_to(&mut bytes);
    PackedPrimHeader {
        entry_blocks: u32::try_from(entry_recs.len()).ok()?,
        blob_blocks: u32::try_from(blob_recs.len()).ok()?,
        total_entry_bytes: u32::try_from(entries_raw.len()).ok()?,
        total_blob_bytes: u32::try_from(blob_raw.len()).ok()?,
    }
    .write_to(&mut bytes);
    for rec in entry_recs {
        rec.write_to(&mut bytes);
    }
    for s in blob_starts {
        bytes.extend_from_slice(&s.to_le_bytes());
    }
    for rec in blob_recs {
        rec.write_to(&mut bytes);
    }
    bytes.extend_from_slice(&entry_payload);
    bytes.extend_from_slice(&blob_payload);

    let range_end = end.next_multiple_of(8).min(program.rodata.len());
    let aligned_new = bytes.len().next_multiple_of(8);
    let saved = (range_end - start).checked_sub(aligned_new)?;
    if saved < MIN_SAVING {
        return None;
    }

    // If module reflection follows `beamc_prim_table`, shrink its displacement in `beamc_export_table`.
    let mut reflection_patch = None;
    if let Some(export) = symbol(program, SYM_EXPORT_TABLE) {
        let export_off = export.offset as usize;
        let marker = export_off + offset_of!(TableHeader, extra);
        let export_extra = word(&program.rodata, marker)?;
        if export_extra & CODE_EXPORT_REFLECTION != 0 {
            let disp = (export_extra & !CODE_EXPORT_FLAGS) as usize;
            let target = export_off.checked_add(disp)?;
            if export_off < start && target >= range_end {
                let new_disp = disp.checked_sub(saved)?;
                reflection_patch = Some((marker, (export_extra & CODE_EXPORT_FLAGS) | new_disp as u32));
            }
        }
    }

    let size = replace(program, start..range_end, bytes)?;
    program.symbols[index].size = size;
    if let Some((marker, new_extra)) = reflection_patch {
        program.rodata[marker..marker + 4].copy_from_slice(&new_extra.to_le_bytes());
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::abi_names::PROGRAM_DESC_MAGIC;
    use beamc_core::Target;

    fn dummy_program(sym_name: &str, rodata: Vec<u8>, sym_size: u32) -> CompiledProgram {
        CompiledProgram {
            target: Target::LinuxX86_64,
            atom_table: Vec::new(),
            text: Vec::new(),
            relocs: Vec::new(),
            funcs: Vec::new(),
            rodata,
            relro: Vec::new(),
            literal_bss_size: 0,
            relro_relocs: Vec::new(),
            symbols: vec![DefinedSymbol {
                name: sym_name.to_owned(),
                section: SymSection::Rodata,
                offset: 0,
                size: sym_size,
                global: true,
                is_func: false,
            }],
            stack_maps: Vec::new(),
            pcln: Vec::new(),
            reflection_atoms: Vec::new(),
            reds_sites: Vec::new(),
            step_addrs: Vec::new(),
            safepoint_rets: Vec::new(),
        }
    }

    fn aligned_buf(bytes: &[u8]) -> Vec<u64> {
        let mut words = vec![0u64; bytes.len().div_ceil(8)];
        unsafe {
            std::ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                words.as_mut_ptr().cast::<u8>(),
                bytes.len(),
            );
        }
        words
    }

    #[test]
    fn metadata_version_rewrite_keeps_descriptor_flags() {
        let mut relro = vec![0u8; 16];
        // Every flag, each alone and all together.
        use beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_BUNDLE;
        use beamc_core::abi_names::PROGRAM_DESC_FLAG_BIF_FAMILIES;
        for flags in [PROGRAM_DESC_FLAG_BIF_FAMILIES, PROGRAM_DESC_FLAG_BUNDLE, PROGRAM_DESC_FLAG_MASK] {
            relro[8..16].copy_from_slice(&(PROGRAM_DESC_MAGIC | flags).to_le_bytes());
            write_metadata_version(Some(8), None, None, true, &mut relro);
            let magic = u64::from_le_bytes(relro[8..16].try_into().unwrap());
            assert_eq!(magic, PROGRAM_DESC_MAGIC_COMPACT_METADATA | flags);
        }
        // Without the flag nothing is added.
        relro[8..16].copy_from_slice(&PROGRAM_DESC_MAGIC.to_le_bytes());
        write_metadata_version(Some(8), None, None, true, &mut relro);
        let magic = u64::from_le_bytes(relro[8..16].try_into().unwrap());
        assert_eq!(magic, PROGRAM_DESC_MAGIC_COMPACT_METADATA);
    }

    #[test]
    fn pack_atoms_plain_dir_roundtrip() {
        // 4096 bytes or more (packed), with a directory under 1024 bytes (not deflated); names
        // sharing prefixes and suffixes, so the directory has aliases.
        let mut names = Vec::with_capacity(300);
        for i in 0..300usize {
            names.push(match i % 3 {
                0 => format!("name_{i:04}_tail"),
                1 => format!("name_{:04}", i - 1),
                _ => format!("{:04}_tail", i - 2),
            });
        }
        let mut raw = Vec::new();
        TableHeader {
            count: names.len() as u32,
            extra: 0,
        }
        .write_to(&mut raw);
        let mut blob = Vec::new();
        for name in &names {
            let offset = blob.len() as u32;
            let len = name.len() as u32;
            AtomTableEntry { offset, len }.write_to(&mut raw);
            blob.extend_from_slice(name.as_bytes());
        }
        raw.extend_from_slice(&blob);
        let raw_size = raw.len() as u32;
        assert!(raw_size >= 4096);
        raw.resize(raw.len().next_multiple_of(8), 0);

        let mut prog = dummy_program(SYM_ATOM_TABLE, raw, raw_size);
        assert!(pack_atoms(&mut prog).is_some());
        assert_eq!(
            word(&prog.rodata, offset_of!(TableHeader, extra)),
            Some(PACKED_ATOMS),
            "expected the packed atom directory format, not deflated"
        );

        let aligned = aligned_buf(&prog.rodata);
        let decoded = unsafe { beamrt::program::read_atoms(aligned.as_ptr() as usize) };
        assert_eq!(decoded, names);
    }

    #[test]
    fn pack_atoms_deflated_dir_roundtrip() {
        let mut names = Vec::with_capacity(2400);
        for i in 0..2400usize {
            // Mix shared prefixes/suffixes and distinct names so directory > 1024 B and compresses.
            names.push(format!("Elixir.Mod{:03}.fn_shared_prefix_{:04}", i / 30, i));
        }
        let mut raw = Vec::new();
        TableHeader {
            count: names.len() as u32,
            extra: 0,
        }
        .write_to(&mut raw);
        let mut blob = Vec::new();
        for name in &names {
            let offset = blob.len() as u32;
            let len = name.len() as u32;
            AtomTableEntry { offset, len }.write_to(&mut raw);
            blob.extend_from_slice(name.as_bytes());
        }
        raw.extend_from_slice(&blob);
        let raw_size = raw.len() as u32;
        raw.resize(raw.len().next_multiple_of(8), 0);

        let mut prog = dummy_program(SYM_ATOM_TABLE, raw, raw_size);
        assert!(pack_atoms(&mut prog).is_some());
        assert_eq!(
            word(&prog.rodata, offset_of!(TableHeader, extra)),
            Some(PACKED_ATOMS_DEFLATED_DIR),
            "expected deflated atom directory format"
        );

        let aligned = aligned_buf(&prog.rodata);
        let decoded = unsafe { beamrt::program::read_atoms(aligned.as_ptr() as usize) };
        assert_eq!(decoded, names);
    }

    #[test]
    fn pack_exports_deflated_roundtrip() {
        // 40 modules x 40 functions = 1,600 entries (12,800 B > 8 KiB block size).
        let mut expected_rows = Vec::new();
        let mut raw = Vec::new();
        let count = 40u32 * 40u32;
        let entries_bytes = size_of::<TableHeader>() + count as usize * size_of::<CodeExportEntry>();
        let refl_disp = entries_bytes.next_multiple_of(8) as u32;
        TableHeader {
            count,
            extra: CODE_EXPORT_REFLECTION | refl_disp,
        }
        .write_to(&mut raw);
        for m in 1..=40u32 {
            for f in 1..=40u32 {
                let arity = f % 6;
                let xentry = 0x1000 + (m * 100 + f) * 16;
                CodeExportEntry {
                    mod_atom: m,
                    fun_atom: f,
                    arity,
                    code: xentry,
                    cabi: 0,
                    xentry,
                }
                .write_to(&mut raw);
                expected_rows.push((m, f, arity, xentry as usize));
            }
        }
        let raw_size = raw.len() as u32;
        raw.resize(refl_disp as usize, 0);
        // Append a dummy reflection header at `refl_disp`.
        TableHeader { count: 0, extra: 0 }.write_to(&mut raw);

        let mut prog = dummy_program(SYM_EXPORT_TABLE, raw, raw_size);
        assert!(pack_exports(&mut prog).is_some());
        assert_eq!(
            word(
                &prog.rodata,
                size_of::<TableHeader>() + offset_of!(CompactExportHeader, reserved)
            ),
            Some(COMPACT_EXPORT_DEFLATED_ENTRIES),
            "expected deflated compact export entries"
        );

        let aligned = aligned_buf(&prog.rodata);
        let base = 0x4000_0000usize;
        let queries: Vec<_> = expected_rows.iter().map(|&(m, f, a, _)| (m, f, a)).collect();
        // Check owner lookups spanning first, middle (cross-block), and final blocks.
        let owner_samples: Vec<_> = [0usize, 1023, 1024, 1599]
            .into_iter()
            .map(|i| base + expected_rows[i].3)
            .collect();
        let mods: Vec<u32> = (1..=40).collect();

        let beamrt::program::CompactExportsTestResult {
            lookups,
            owners,
            mod_exports,
        } = unsafe {
            beamrt::program::decode_compact_exports_for_test(
                aligned.as_ptr() as usize,
                base,
                &queries,
                &owner_samples,
                &mods,
            )
            .expect("decode_compact_exports_for_test")
        };

        for (i, &(m, f, a, xentry)) in expected_rows.iter().enumerate() {
            assert_eq!(lookups[i], Some(base + xentry), "lookup mismatch at ({m},{f},{a})");
        }
        for (slot, idx) in [0usize, 1023, 1024, 1599].into_iter().enumerate() {
            let (m, f, _, _) = expected_rows[idx];
            assert_eq!(owners[slot], Some((m, f)), "owner mismatch at row {idx}");
        }
        for (mi, &m) in mods.iter().enumerate() {
            let want: Vec<(u32, u32)> = (1..=40u32).map(|f| (f, f % 6)).collect();
            assert_eq!(mod_exports[mi], want, "module_exports mismatch for mod {m}");
        }
    }

    #[test]
    fn pack_prims_deflated_roundtrip() {
        // 2,500 entries (20,000 B > 16 KiB entry block) + payloads spanning multiple 16 KiB blob
        // chunks including an oversized 20 KiB single payload.
        let count = 2500usize;
        let mut entries = Vec::with_capacity(count);
        let mut blob = Vec::new();
        let mut expected = Vec::with_capacity(count);
        for i in 0..count {
            let opcode = (i % 49) as u32 + 1;
            let payload_offset = blob.len() as u32;
            let payload: Vec<u8> = if i == 1234 {
                // Oversized payload (> 16 KiB) to verify record-aligned chunking never splits it.
                (0..20_000usize).map(|j| ((j * 7 + i) & 0xff) as u8).collect()
            } else {
                let len = 16 + (i % 4) * 8;
                (0..len).map(|j| ((i + j * 3) & 0xff) as u8).collect()
            };
            blob.extend_from_slice(&payload);
            entries.push(PrimTableEntry {
                opcode,
                payload_offset,
                payload_len: payload.len() as u32,
                reserved: 0,
            });
            expected.push((opcode, payload));
        }

        let mut raw = Vec::new();
        TableHeader {
            count: count as u32,
            extra: 0,
        }
        .write_to(&mut raw);
        for e in entries {
            e.write_to(&mut raw);
        }
        raw.extend_from_slice(&blob);
        let raw_size = raw.len() as u32;
        raw.resize(raw.len().next_multiple_of(8), 0);

        let mut prog = dummy_program(SYM_PRIM_TABLE, raw, raw_size);
        assert!(pack_prims(&mut prog).is_some());
        assert_eq!(
            word(&prog.rodata, offset_of!(TableHeader, extra)),
            Some(PACKED_PRIM_TABLE),
            "expected packed prim table format"
        );

        let aligned = aligned_buf(&prog.rodata);
        beamrt::prim::set_prim_table(aligned.as_ptr() as usize);
        for (i, (want_op, want_payload)) in expected.iter().enumerate() {
            let got = unsafe {
                beamrt::prim::read_descriptor_bytes_for_test(i as u64, want_payload.len())
            }
            .unwrap_or_else(|| panic!("missing prim descriptor {i}"));
            assert_eq!(got.0, *want_op, "opcode mismatch at prim {i}");
            assert_eq!(got.1, *want_payload, "payload mismatch at prim {i}");
        }
        beamrt::prim::set_prim_table(0);
    }
}
