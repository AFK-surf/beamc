use super::{
    enc_err, put_u32, put_u64, CompileError, DefinedSymbol, LitArea, RelocKind, Relocation, String,
    SymSection, Vec,
};
use crate::abi;
use crate::abi_names::tables::{
    LiteralAreaHeader, PackedLiteralAreaHeader, LITERAL_OFFSET_TABLE, PACKED_LITERAL_OFFSET_TABLE,
    PACKED_LITERAL_READONLY,
};
use core::mem::{offset_of, size_of};

pub(crate) const PURE_LITERALS: &str = "beamc_pure_literals";
const LITERAL_STORAGE: &str = "beamc_literal_storage";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct LiteralRef {
    pub offset: u32,
    pub readonly: bool,
}

struct PackedWords {
    bytes: Vec<u8>,
    words: u32,
    bitmap: u64,
    bitmap_at: usize,
}

impl PackedWords {
    fn new() -> Self {
        Self {
            bytes: Vec::new(),
            words: 0,
            bitmap: 0,
            bitmap_at: 0,
        }
    }

    fn push(&mut self, word: u64, pointer: Option<LiteralRef>) {
        let bit = self.words % 64;
        if bit == 0 {
            if self.words != 0 {
                self.write_bitmap();
            }
            self.bitmap_at = self.bytes.len();
            self.bitmap = 0;
            put_u64(&mut self.bytes, 0);
        }
        if let Some(child) = pointer {
            self.bitmap |= 1 << bit;
            let flag = if child.readonly {
                PACKED_LITERAL_READONLY
            } else {
                0
            };
            put_u32(&mut self.bytes, child.offset | flag);
        } else {
            put_u64(&mut self.bytes, word);
        }
        self.words += 1;
    }

    fn write_bitmap(&mut self) {
        self.bytes[self.bitmap_at..self.bitmap_at + 8].copy_from_slice(&self.bitmap.to_le_bytes());
    }
}

pub(super) struct LiteralLayout {
    pub references: Vec<LiteralRef>,
    pub storage_len: u32,
    pub ro_base: u32,
}

impl LiteralLayout {
    pub fn format(&self) -> u32 {
        if self.storage_len == 0 {
            LITERAL_OFFSET_TABLE
        } else {
            PACKED_LITERAL_OFFSET_TABLE
        }
    }
}

struct LiteralObject {
    word: usize,
    end: usize,
    fixups: core::ops::Range<usize>,
    tag: u32,
}

/// Place immutable leaves directly in .rodata. Copy pointer-bearing objects to their
/// permanent addresses during registration, using offsets to the leaf or storage base.
pub(super) fn pack_literals(
    input: &LitArea,
    rodata: &mut Vec<u8>,
    relro: &mut Vec<u8>,
    relro_relocs: &mut Vec<Relocation>,
    symbols: &mut Vec<DefinedSymbol>,
) -> Result<LiteralLayout, CompileError> {
    if input.words.len() > u32::MAX as usize / 8 {
        return Err(enc_err("literal storage exceeds 32-bit offsets"));
    }
    let mut objects: Vec<LiteralObject> = Vec::new();
    let mut fixup = 0;
    for (&is_ptr, &offset) in input.is_ptr.iter().zip(&input.ptr_off) {
        if is_ptr {
            let word = offset as usize / 8;
            if let Some(prev) = objects.last_mut() {
                prev.end = word;
                while fixup < input.relocs.len() && (input.relocs[fixup].0 as usize) < word {
                    fixup += 1;
                }
                prev.fixups.end = fixup;
            }
            objects.push(LiteralObject {
                word,
                end: input.words.len(),
                fixups: fixup..input.relocs.len(),
                tag: offset % 8,
            });
        }
    }
    let mut fingerprints = Vec::new();
    fingerprints.resize(input.words.len(), (0u32, 0u64));
    let mut order = Vec::with_capacity(objects.len());
    for (i, obj) in objects.iter().enumerate() {
        let mut depth = 0;
        let mut hash = u64::from(obj.tag);
        let mut fixups = input.relocs[obj.fixups.clone()].iter().peekable();
        for w in obj.word..obj.end {
            let value = match fixups.peek() {
                Some(&&(word, target)) if word as usize == w => {
                    fixups.next();
                    let (child_depth, child_hash) = fingerprints[target as usize / 8];
                    depth = depth.max(child_depth + 1);
                    child_hash
                }
                _ => input.words[w],
            };
            hash = (hash.rotate_left(5) ^ value).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        fingerprints[obj.word] = (depth, hash);
        order.push((depth, hash, i));
    }
    order.sort_unstable_by_key(|&(depth, hash, index)| (depth, hash, index));

    let ro_base = rodata.len() as u32;
    let rel_base = relro.len() as u32;
    let mut packed = PackedWords::new();

    let mut references = Vec::new();
    references.resize(
        input.words.len(),
        LiteralRef {
            offset: 0,
            readonly: false,
        },
    );

    // Phase 1: deduplicate pure leaves (`fixups.is_empty()`, `depth == 0`) by `(hash, content)`,
    // then emit unique leaves into `.rodata` in ascending first-occurrence (module/function) order.
    // This preserves exact hash-consing deduplication while clustering boot/runtime leaves onto
    // contiguous 4 KiB pages instead of scattering them randomly by 64-bit hash.
    let mut leaf_canon: Vec<usize> = Vec::new();
    leaf_canon.resize(objects.len(), usize::MAX);
    let mut unique_leaves: Vec<usize> = Vec::new();
    let mut oi = 0;
    while oi < order.len() {
        let (depth, hash, _) = order[oi];
        if depth != 0 {
            break;
        }
        let mut group_end = oi + 1;
        while group_end < order.len() && order[group_end].0 == 0 && order[group_end].1 == hash {
            group_end += 1;
        }
        let mut group_canons: Vec<usize> = Vec::new();
        let mut gi = oi;
        while gi < group_end {
            let index = order[gi].2;
            let obj = &objects[index];
            if obj.fixups.is_empty() {
                let mut found_canon = usize::MAX;
                let mut ci = 0;
                while ci < group_canons.len() {
                    let canon = group_canons[ci];
                    let old = &objects[canon];
                    if obj.tag == old.tag
                        && input.words[obj.word..obj.end] == input.words[old.word..old.end]
                    {
                        found_canon = canon;
                        break;
                    }
                    ci += 1;
                }
                if found_canon != usize::MAX {
                    leaf_canon[index] = found_canon;
                } else {
                    leaf_canon[index] = index;
                    group_canons.push(index);
                    unique_leaves.push(index);
                }
            }
            gi += 1;
        }
        oi = group_end;
    }
    unique_leaves.sort_unstable();
    let mut ui = 0;
    while ui < unique_leaves.len() {
        let index = unique_leaves[ui];
        let obj = &objects[index];
        let offset = rodata.len() as u32 - ro_base;
        let mut w = obj.word;
        while w < obj.end {
            put_u64(rodata, input.words[w]);
            w += 1;
        }
        references[obj.word] = LiteralRef {
            offset: offset + obj.tag,
            readonly: true,
        };
        ui += 1;
    }
    let mut li = 0;
    while li < leaf_canon.len() {
        let canon = leaf_canon[li];
        if canon != usize::MAX && canon != li {
            references[objects[li].word] = references[objects[canon].word];
        }
        li += 1;
    }

    // Phase 2: deduplicate and emit pointer-bearing objects (`!fixups.is_empty()`) in depth order.
    let mut previous: Option<(u32, u64, usize)> = None;
    for (depth, hash, index) in order {
        let obj = &objects[index];
        if obj.fixups.is_empty() {
            continue;
        }
        let found = match previous {
            Some((d, h, last)) if d == depth && h == hash => {
                let old = &objects[last];
                let this_words = &input.words[obj.word..obj.end];
                let old_words = &input.words[old.word..old.end];
                let this_fixups = &input.relocs[obj.fixups.clone()];
                let old_fixups = &input.relocs[old.fixups.clone()];
                if obj.tag == old.tag
                    && this_words == old_words
                    && this_fixups.len() == old_fixups.len()
                    && this_fixups
                        .iter()
                        .zip(old_fixups)
                        .all(|(&(a, x), &(b, y))| {
                            a as usize - obj.word == b as usize - old.word
                                && references[x as usize / 8] == references[y as usize / 8]
                        })
                {
                    Some(references[old.word])
                } else {
                    None
                }
            }
            _ => None,
        };
        let reference = if let Some(reference) = found {
            reference
        } else {
            let offset = packed.words * 8;
            let mut fixups = input.relocs[obj.fixups.clone()].iter().peekable();
            for word in obj.word..obj.end {
                let pointer = match fixups.peek() {
                    Some(&&(slot, target)) if slot as usize == word => {
                        fixups.next();
                        Some(references[target as usize / 8])
                    }
                    _ => None,
                };
                packed.push(input.words[word], pointer);
            }
            LiteralRef {
                offset: offset + obj.tag,
                readonly: false,
            }
        };
        references[obj.word] = reference;
        previous = Some((depth, hash, index));
    }

    let ro_size = rodata.len() as u32 - ro_base;
    let storage_len = packed.words * 8;
    let encoded_len = u32::try_from(packed.bytes.len())
        .map_err(|_| enc_err("encoded literals exceed 32-bit offsets"))?;
    relro_relocs.push(Relocation {
        offset: rel_base,
        symbol: String::from(PURE_LITERALS),
        kind: RelocKind::Abs64,
        addend: 0,
    });
    if storage_len == 0 {
        LiteralAreaHeader {
            ro_base: 0,
            ro_len: ro_size,
            relro_len: size_of::<LiteralAreaHeader>() as u32,
        }
        .write_to(relro);
    } else {
        packed.write_bitmap();
        rodata.extend_from_slice(&packed.bytes);
        PackedLiteralAreaHeader {
            ro_base: 0,
            storage_base: 0,
            ro_len: ro_size,
            storage_len,
            encoded_len,
            reserved: 0,
        }
        .write_to(relro);
        relro_relocs.push(Relocation {
            offset: rel_base + offset_of!(PackedLiteralAreaHeader, storage_base) as u32,
            symbol: String::from(LITERAL_STORAGE),
            kind: RelocKind::Abs64,
            addend: 0,
        });
        symbols.push(DefinedSymbol {
            name: String::from(LITERAL_STORAGE),
            section: SymSection::Bss,
            offset: 0,
            size: storage_len,
            global: false,
            is_func: false,
        });
    }
    let rel_size = relro.len() as u32 - rel_base;
    symbols.push(DefinedSymbol {
        name: String::from(PURE_LITERALS),
        section: SymSection::Rodata,
        offset: ro_base,
        size: ro_size,
        global: false,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_LITERALS),
        section: SymSection::Relro,
        offset: rel_base,
        size: rel_size,
        global: true,
        is_func: false,
    });
    Ok(LiteralLayout {
        references,
        storage_len,
        ro_base,
    })
}
