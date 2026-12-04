//! Pack standalone metadata before serializing the object.

use std::io::Write;
use std::mem::{offset_of, size_of};
use std::ops::Range;

use beamc_core::abi::{SYM_ATOM_TABLE, SYM_EXPORT_TABLE};
use beamc_core::abi_names::tables::{
    AtomTableEntry, CodeExportEntry, CompactExportEntry, CompactExportHeader, CompactExportModule,
    ModuleReflectionEntry, PackedAtomHeader, ReflectionBlock, TableHeader,
    CODE_EXPORT_COMPACT_ENTRIES, CODE_EXPORT_FLAGS, CODE_EXPORT_PACKED_REFLECTION,
    CODE_EXPORT_REFLECTION, PACKED_ATOMS, PROGRAM_DESC_MAGIC_COMPACT_METADATA,
    PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS, PROGRAM_DESC_MAGIC_DELTA_PCLN, REFLECTION_BLOCK_BYTES,
    REFLECTION_RAW_BLOCK,
};
use beamc_core::abi_names::PROGRAM_DESC_FLAG_BIF_FAMILIES;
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
    let flags = magic(relro) & PROGRAM_DESC_FLAG_BIF_FAMILIES;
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
    reflection || atoms || exports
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

fn deflate(input: &[u8]) -> Option<Vec<u8>> {
    let mut encoder = ZlibEncoder::new(Vec::new(), Compression::default());
    encoder.write_all(input).ok()?;
    encoder.finish().ok()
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

    let mut blocks = Vec::new();
    let mut payload = Vec::new();
    for chunk in raw.chunks(REFLECTION_BLOCK_BYTES) {
        let offset = u32::try_from(payload.len()).ok()?;
        let raw_len = chunk.len() as u32;
        let packed = deflate(chunk)?;
        let len = if packed.len() < chunk.len() {
            payload.extend_from_slice(&packed);
            packed.len() as u32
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
    let size = size_of::<TableHeader>()
        + size_of::<CompactExportHeader>()
        + modules.len() * size_of::<CompactExportModule>()
        + entries.len() * size_of::<CompactExportEntry>();
    let saved = u32::try_from(source.len().checked_sub(size)?).ok()?;
    let displacement = (extra & !CODE_EXPORT_FLAGS).checked_sub(saved)?;
    let mut bytes = Vec::with_capacity(size);
    TableHeader {
        count,
        extra: (extra & CODE_EXPORT_FLAGS) | displacement | CODE_EXPORT_COMPACT_ENTRIES,
    }
    .write_to(&mut bytes);
    CompactExportHeader {
        module_count: modules.len() as u32,
        reserved: 0,
    }
    .write_to(&mut bytes);
    for module in modules {
        module.write_to(&mut bytes);
    }
    for entry in entries {
        entry.write_to(&mut bytes);
    }
    program.symbols[index].size = replace(program, start..end, bytes)?;
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::abi_names::PROGRAM_DESC_MAGIC;

    #[test]
    fn metadata_version_rewrite_keeps_descriptor_flags() {
        let mut relro = vec![0u8; 16];
        let flagged = PROGRAM_DESC_MAGIC | PROGRAM_DESC_FLAG_BIF_FAMILIES;
        relro[8..16].copy_from_slice(&flagged.to_le_bytes());
        write_metadata_version(Some(8), None, None, true, &mut relro);
        let magic = u64::from_le_bytes(relro[8..16].try_into().unwrap());
        assert_eq!(
            magic,
            PROGRAM_DESC_MAGIC_COMPACT_METADATA | PROGRAM_DESC_FLAG_BIF_FAMILIES
        );
        // Without the flag nothing is added.
        relro[8..16].copy_from_slice(&PROGRAM_DESC_MAGIC.to_le_bytes());
        write_metadata_version(Some(8), None, None, true, &mut relro);
        let magic = u64::from_le_bytes(relro[8..16].try_into().unwrap());
        assert_eq!(magic, PROGRAM_DESC_MAGIC_COMPACT_METADATA);
    }
}
