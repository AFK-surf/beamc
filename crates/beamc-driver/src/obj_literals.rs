//! Compress the packed literal stream during object serialization, after function
//! encoding and cache lookup. Read-only leaves and BSS references keep their offsets.

use std::io::Write;
use std::mem::{offset_of, size_of};

use beamc_core::abi::{SYM_EXPORT_TABLE, SYM_LITERALS, SYM_RECORD_TABLE};
use beamc_core::abi_names::tables::{
    PackedLiteralAreaHeader, TableHeader, CODE_EXPORT_FLAGS, CODE_EXPORT_REFLECTION,
    PACKED_LITERAL_COLUMN_DEFLATE_TABLE, PACKED_LITERAL_COLUMN_WORDS, PACKED_LITERAL_DEFLATE_TABLE,
    PACKED_LITERAL_OFFSET_TABLE,
};
use beamc_core::encode::{CompiledProgram, DefinedSymbol, RelocKind, SymSection};
use flate2::{write::ZlibEncoder, Compression};

use crate::obj_pcln::PackedPcln;
use crate::obj_stackmap::{metadata_descriptor, SharedStackRoots};

const MIN_SAVING: usize = 1024;

pub(crate) struct CompressedMetadata {
    pub(crate) metadata: Option<usize>,
    pub(crate) literal_stream: Option<LiteralStream>,
    pub(crate) packed_pcln: Option<PackedPcln>,
    pub(crate) shared_roots: Option<SharedStackRoots>,
}

/// Compress the object's literal stream, pcln table, and shared stack-root table.
///
/// When `worker_threads() > 1`, `LiteralStream::compress` (up to 2 threads, no `par_map`)
/// overlaps with `PackedPcln::compress` followed by `SharedStackRoots::encode`, each of which
/// runs on the shared `par_map` pool without competing for it.
pub(crate) fn compress_object_metadata(p: &CompiledProgram) -> CompressedMetadata {
    let metadata = metadata_descriptor(p);
    let standalone = metadata.is_some();
    let level = crate::standalone_metadata_compression(standalone);
    let certified = crate::pipeline::certified_build();
    let (literal_stream, packed_pcln, shared_roots) = if crate::pipeline::worker_threads() > 1 {
        std::thread::scope(|s| {
            let lit_h = s.spawn(|| LiteralStream::compress(p, level, standalone, certified));
            let pcln = PackedPcln::compress(p, level, standalone);
            let stack = metadata.and_then(|descriptor| SharedStackRoots::encode(p, descriptor));
            let lit = lit_h
                .join()
                .unwrap_or_else(|e| std::panic::resume_unwind(e));
            (lit, pcln, stack)
        })
    } else {
        (
            LiteralStream::compress(p, level, standalone, certified),
            PackedPcln::compress(p, level, standalone),
            metadata.and_then(|descriptor| SharedStackRoots::encode(p, descriptor)),
        )
    };
    CompressedMetadata {
        metadata,
        literal_stream,
        packed_pcln,
        shared_roots,
    }
}

pub(crate) struct LiteralStream {
    start: usize,
    record: usize,
    encoded_len_at: usize,
    reflection: Option<(usize, u32)>,
    compressed: Vec<u8>,
    format: u32,
    saved: usize,
}

impl LiteralStream {
    /// `None` leaves the stream as core emitted it. A certified build never rewrites it: the
    /// image is exactly what core returns (DRIVER-PIPELINE), and the certified object-table check
    /// does not decode the literal stream.
    pub(crate) fn compress(
        p: &CompiledProgram,
        level: Compression,
        standalone: bool,
        certified: bool,
    ) -> Option<Self> {
        if certified || p.literal_bss_size == 0 {
            return None;
        }
        let symbol = |name, section| {
            p.symbols
                .iter()
                .rev()
                .find(|s| s.name == name && s.section == section)
        };
        let header = symbol(SYM_LITERALS, SymSection::Relro)?.offset as usize;
        let record = symbol(SYM_RECORD_TABLE, SymSection::Rodata)?.offset as usize;
        if u32_at(&p.rodata, record + offset_of!(TableHeader, extra))?
            != PACKED_LITERAL_OFFSET_TABLE
        {
            return None;
        }
        let ro_base_at = header + offset_of!(PackedLiteralAreaHeader, ro_base);
        let leaf_reloc = p.relro_relocs.iter().find(|r| {
            r.offset as usize == ro_base_at && r.kind == RelocKind::Abs64 && r.addend == 0
        })?;
        let leaf_base = symbol(leaf_reloc.symbol.as_str(), SymSection::Rodata)?.offset as usize;
        let ro_len = u32_at(
            &p.relro,
            header + offset_of!(PackedLiteralAreaHeader, ro_len),
        )?;
        let start = leaf_base.checked_add(ro_len as usize)?;
        let encoded_len_at = header + offset_of!(PackedLiteralAreaHeader, encoded_len);
        let encoded_len = u32_at(&p.relro, encoded_len_at)? as usize;
        let end = start.checked_add(encoded_len)?;
        // The record table follows the stream. Retain its alignment and the
        // relative positions of all subsequent tables.
        if !start.is_multiple_of(8)
            || end.next_multiple_of(8) != record
            || encoded_len <= MIN_SAVING
        {
            return None;
        }
        let raw = p.rodata.get(start..end)?;
        let storage_len = u32_at(
            &p.relro,
            header + offset_of!(PackedLiteralAreaHeader, storage_len),
        )?;
        let try_columns =
            standalone && raw.len() >= PACKED_LITERAL_COLUMN_WORDS && storage_len.is_multiple_of(8);
        let deflate_plain = || -> Option<Vec<u8>> {
            let mut encoder = ZlibEncoder::new(Vec::new(), level);
            encoder.write_all(raw).ok()?;
            encoder.finish().ok()
        };
        let (plain_res, columns_res) = if try_columns && crate::pipeline::worker_threads() > 1 {
            std::thread::scope(|s| {
                let col_h = s.spawn(|| compress_literal_columns(raw, storage_len as usize / 8, level));
                let plain = deflate_plain();
                let cols = col_h
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e));
                (plain, cols)
            })
        } else {
            let plain = deflate_plain();
            let cols = try_columns
                .then(|| compress_literal_columns(raw, storage_len as usize / 8, level))
                .flatten();
            (plain, cols)
        };
        let mut compressed = plain_res?;
        let mut format = PACKED_LITERAL_DEFLATE_TABLE;
        if let Some(columns) = columns_res {
            if columns.len().next_multiple_of(8) < compressed.len().next_multiple_of(8) {
                compressed = columns;
                format = PACKED_LITERAL_COLUMN_DEFLATE_TABLE;
            }
        }
        let saved = (record - start).checked_sub(compressed.len().next_multiple_of(8))?;
        if saved < MIN_SAVING {
            return None;
        }
        // Unlike the section symbols, module reflection is addressed by a
        // displacement stored in the export header. This displacement spans
        // the packed stream and must shrink along with it.
        let mut reflection = None;
        if let Some(export) = symbol(SYM_EXPORT_TABLE, SymSection::Rodata) {
            let export = export.offset as usize;
            let marker = export + offset_of!(TableHeader, extra);
            let extra = u32_at(&p.rodata, marker)?;
            if extra & CODE_EXPORT_REFLECTION != 0 {
                let flags = CODE_EXPORT_FLAGS;
                let displacement = (extra & !flags) as usize;
                let target = export.checked_add(displacement)?;
                if marker + size_of::<u32>() > start
                    || target < record
                    || target + size_of::<TableHeader>() > p.rodata.len()
                {
                    return None;
                }
                reflection = Some((marker, (extra & flags) | (displacement - saved) as u32));
            }
        }
        Some(Self {
            start,
            record,
            encoded_len_at,
            reflection,
            compressed,
            format,
            saved,
        })
    }

    pub(crate) fn uses_literal_columns(&self) -> bool {
        self.format == PACKED_LITERAL_COLUMN_DEFLATE_TABLE
    }

    pub(crate) fn rodata_len(
        stream: Option<&Self>,
        pcln: Option<&PackedPcln>,
        stack: Option<&SharedStackRoots>,
        p: &CompiledProgram,
    ) -> usize {
        let len = p.rodata.len() - stream.map_or(0, |s| s.saved)
            - stack.map_or(0, SharedStackRoots::saved);
        pcln.map_or(len, |p| p.rodata_len(len))
    }

    pub(crate) fn symbol_offset(
        stream: Option<&Self>,
        pcln: Option<&PackedPcln>,
        stack: Option<&SharedStackRoots>,
        symbol: &DefinedSymbol,
    ) -> u32 {
        if symbol.section != SymSection::Rodata {
            return symbol.offset;
        }
        let offset = symbol.offset as usize;
        Self::offset(stream, pcln, stack, offset) as u32
    }

    fn offset(stream: Option<&Self>, pcln: Option<&PackedPcln>, stack: Option<&SharedStackRoots>, offset: usize) -> usize {
        pcln.map_or(offset, |p| p.shift(offset))
            - stack.map_or(0, |s| offset - s.shift(offset))
            - stream.filter(|s| offset >= s.record).map_or(0, |s| s.saved)
    }

    pub(crate) fn write_rodata(
        stream: Option<&Self>,
        pcln: Option<&PackedPcln>,
        stack: Option<&SharedStackRoots>,
        rodata: &[u8],
        out: &mut Vec<u8>,
    ) {
        let section_start = out.len();
        let before_literals = stream.map_or(rodata.len(), |s| s.start);
        let prefix = &rodata[..before_literals];
        let begin = if let Some(s) = stack {
            out.extend_from_slice(&prefix[..s.start]);
            out.extend_from_slice(&s.bytes);
            s.end
        } else {
            0
        };
        let stack_saved = stack.map_or(0, SharedStackRoots::saved);
        if let Some(p) = pcln {
            p.write_prefix(prefix, begin, out);
        } else {
            out.extend_from_slice(&prefix[begin..]);
        }
        if let Some(s) = stream {
            out.extend_from_slice(&s.compressed);
            let record = pcln.map_or(s.record, |p| p.shift(s.record));
            let new_record = section_start + record - s.saved - stack_saved;
            out.resize(new_record, 0);
            out.extend_from_slice(&rodata[s.record..]);
            put_u32(out, new_record + offset_of!(TableHeader, extra), s.format);
            if let Some((marker, value)) = s.reflection {
                let marker = pcln.map_or(marker, |p| p.shift(marker));
                put_u32(out, section_start + marker - stack_saved, value);
            }
        }
        if let Some(p) = pcln {
            p.write_payload(section_start, p.start() - stack_saved, out);
        }
    }

    pub(crate) fn write_relro(stream: Option<&Self>, relro: &[u8], out: &mut Vec<u8>) {
        let start = out.len();
        out.extend_from_slice(relro);
        if let Some(s) = stream {
            put_u32(out, start + s.encoded_len_at, s.compressed.len() as u32);
        }
    }
}

fn compress_literal_columns(
    mut raw: &[u8],
    word_count: usize,
    level: Compression,
) -> Option<Vec<u8>> {
    let mut encoder = ZlibEncoder::new(Vec::new(), level);
    let mut immediate = Vec::new();
    let mut pointers = Vec::new();
    let mut low = Vec::new();
    let mut columns = Vec::new();
    let mut remaining = word_count;
    while remaining != 0 {
        let block = remaining.min(PACKED_LITERAL_COLUMN_WORDS);
        immediate.clear();
        pointers.clear();
        low.clear();
        columns.clear();
        for group in (0..block).step_by(64) {
            let (head, rest) = raw.split_first_chunk::<8>()?;
            raw = rest;
            columns.extend_from_slice(head);
            let mut bitmap = u64::from_le_bytes(*head);
            for _ in 0..(block - group).min(64) {
                let (width, words) = if bitmap & 1 == 0 {
                    (8, &mut immediate)
                } else {
                    (4, &mut pointers)
                };
                let (word, rest) = raw.split_at_checked(width)?;
                raw = rest;
                words.extend_from_slice(word);
                low.push(word[0]);
                bitmap >>= 1;
            }
            if bitmap != 0 {
                return None;
            }
        }
        for (width, words) in [(8, &immediate), (4, &pointers)] {
            for lane in 1..width {
                columns.extend(words.iter().skip(lane).step_by(width).copied());
            }
        }
        columns.extend_from_slice(&low);
        encoder.write_all(&columns).ok()?;
        remaining -= block;
    }
    if !raw.is_empty() {
        return None;
    }
    encoder.finish().ok()
}

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(at..)?.first_chunk()?))
}

fn put_u32(bytes: &mut [u8], at: usize, word: u32) {
    bytes[at..at + 4].copy_from_slice(&word.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::{encode::Relocation, Target};
    use std::io::Read;

    fn program(encoded: &[u8]) -> CompiledProgram {
        let mut rodata = vec![0x42; 16];
        rodata.extend_from_slice(encoded);
        rodata.resize(rodata.len().next_multiple_of(8), 0);
        let record = rodata.len() as u32;
        TableHeader {
            count: 0,
            extra: PACKED_LITERAL_OFFSET_TABLE,
        }
        .write_to(&mut rodata);
        let mut relro = Vec::new();
        PackedLiteralAreaHeader {
            ro_base: 0,
            storage_base: 0,
            ro_len: 8,
            storage_len: 8,
            encoded_len: encoded.len() as u32,
            reserved: 0,
        }
        .write_to(&mut relro);
        let symbol = |name: &str, section, offset, size| DefinedSymbol {
            name: name.into(),
            section,
            offset,
            size,
            global: true,
            is_func: false,
        };
        CompiledProgram {
            target: Target::LinuxX86_64,
            atom_table: Vec::new(),
            text: Vec::new(),
            relocs: Vec::new(),
            funcs: Vec::new(),
            rodata,
            relro,
            literal_bss_size: 8,
            reflection_atoms: Vec::new(),
            reds_sites: Vec::new(),
            step_addrs: Vec::new(),
            safepoint_rets: Vec::new(),
            relro_relocs: vec![Relocation {
                offset: 0,
                symbol: "leaves".into(),
                kind: RelocKind::Abs64,
                addend: 0,
            }],
            symbols: vec![
                symbol("leaves", SymSection::Rodata, 8, 8),
                symbol(SYM_RECORD_TABLE, SymSection::Rodata, record, 8),
                symbol(SYM_LITERALS, SymSection::Relro, 0, 32),
            ],
            stack_maps: Vec::new(),
            pcln: Vec::new(),
        }
    }

    #[test]
    fn compresses_stream_and_rewrites_layout_without_moving_leaves() {
        let encoded = vec![0x35; 8193];
        let p = program(&encoded);
        let stream =
            LiteralStream::compress(&p, Compression::fast(), false, false).expect("compressible stream");
        let mut rodata = Vec::new();
        LiteralStream::write_rodata(Some(&stream), None, None, &p.rodata, &mut rodata);
        assert_eq!(rodata.len(), LiteralStream::rodata_len(Some(&stream), None, None, &p));
        assert_eq!(rodata[..16], p.rodata[..16]);
        let record = LiteralStream::symbol_offset(Some(&stream), None, None, &p.symbols[1]) as usize;
        assert!(record.is_multiple_of(8));
        assert_eq!(
            u32_at(&rodata, record + offset_of!(TableHeader, extra)),
            Some(PACKED_LITERAL_DEFLATE_TABLE)
        );
        assert_eq!(
            LiteralStream::symbol_offset(Some(&stream), None, None, &p.symbols[0]),
            8
        );
        let mut relro = Vec::new();
        LiteralStream::write_relro(Some(&stream), &p.relro, &mut relro);
        let encoded_len = u32_at(&relro, offset_of!(PackedLiteralAreaHeader, encoded_len)).unwrap();
        let mut decoded = Vec::new();
        flate2::bufread::ZlibDecoder::new(&rodata[16..16 + encoded_len as usize])
            .read_to_end(&mut decoded)
            .unwrap();
        assert_eq!(decoded, encoded);
    }

    #[test]
    fn certified_build_leaves_stream_unchanged() {
        let encoded = vec![0x35; 8193];
        let p = program(&encoded);
        assert!(LiteralStream::compress(&p, Compression::fast(), false, false).is_some());
        assert!(LiteralStream::compress(&p, Compression::fast(), false, true).is_none());
        assert!(LiteralStream::compress(&p, Compression::fast(), true, true).is_none());
    }

    #[test]
    fn leaves_tiny_or_incompressible_stream_unchanged() {
        let mut random = 0x18df_e328_7cbe_6733u64;
        let opaque: Vec<_> = (0..8192)
            .map(|_| {
                random ^= random << 13;
                random ^= random >> 7;
                random ^= random << 17;
                random as u8
            })
            .collect();
        for raw in [&[0; 64][..], &opaque] {
            let p = program(raw);
            assert!(LiteralStream::compress(&p, Compression::fast(), false, false).is_none());
            let object = crate::obj_elf::write_elf(&p).unwrap();
            assert_eq!(
                crate::obj_elf::read_section(&object, ".rodata"),
                Some(p.rodata)
            );
        }
    }

    #[test]
    fn preserves_export_relative_reflection_and_local_fun_flag() {
        let mut p = program(&[0; 4096]);
        let original_reflection = p.rodata.len() as u32;
        let flags = CODE_EXPORT_REFLECTION | beamc_core::abi_names::tables::CODE_EXPORT_LOCAL_FUNS;
        put_u32(
            &mut p.rodata,
            offset_of!(TableHeader, extra),
            flags | original_reflection,
        );
        let reflection = [1, 2, 3, 4, 5, 6, 7, 8];
        p.rodata.extend_from_slice(&reflection);
        p.symbols.push(DefinedSymbol {
            name: SYM_EXPORT_TABLE.into(),
            section: SymSection::Rodata,
            offset: 0,
            size: size_of::<TableHeader>() as u32,
            global: true,
            is_func: false,
        });
        let object = crate::obj_elf::write_elf(&p).unwrap();
        let rodata = crate::obj_elf::read_section(&object, ".rodata").unwrap();
        let extra = u32_at(&rodata, offset_of!(TableHeader, extra)).unwrap();
        assert_eq!(extra & flags, flags);
        let shifted = (extra & !flags) as usize;
        assert!(shifted < original_reflection as usize);
        assert_eq!(&rodata[shifted..], &reflection);
    }
}
