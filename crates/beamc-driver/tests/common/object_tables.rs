//! The tables a written object holds, read back from its bytes as the runtime reads them
//! (`f0_compiled_data`, `image_read_tests`).

use beamc_core::abi::{GcLocKind, GcRootKind, StackMapEntry, StackMapRoot};
use beamc_core::{encode, Target};

/// `(module, function, arity, xentry)` of each row of the export table (`beamc_export_table`:
/// `[count, CODE_OFFSET_TABLE]` then 24-byte rows `m, f, arity, text_offset, cabi, xentry`).
pub fn exports(out: &encode::CompiledProgram) -> Vec<(u32, u32, u32, u32)> {
    let sym = out.symbols.iter().find(|d| d.name == beamc_core::abi::SYM_EXPORT_TABLE).expect("export table");
    let t = &out.rodata[sym.offset as usize..(sym.offset + sym.size) as usize];
    // The image holds the plain rows; only the writer packs them. So the two sides of the
    // object-vs-image comparison never go through the same decoding branch.
    let extra = u32::from_le_bytes(t[4..8].try_into().unwrap());
    assert_eq!(extra & beamc_core::abi_names::tables::CODE_EXPORT_COMPACT_ENTRIES, 0, "the image's export table is packed");
    export_rows(t).expect("the image's export table decodes")
}

/// What the written object (`write_object`, ELF on both Linux targets) holds, read back from its
/// bytes alone: the code (the whole `.text` section: the writer pads the code with no-ops to
/// `TEXT_ALIGN`, and the object does not record the unpadded length), the stack-map rows (decoded by the extracted
/// `objtab::decode_stack_maps`, as `verify_object_tables` reads a descriptor-less object), and the
/// export rows (`beamc_export_table`).
pub struct ObjTables {
    pub text: Vec<u8>,
    pub rows: Vec<StackMapEntry>,
    /// `None`: a block-deflated compact export table (`COMPACT_EXPORT_DEFLATED_ENTRIES`), not
    /// decoded here.
    pub exports: Option<Vec<(u32, u32, u32, u32)>>,
    /// The `.rela.text` rows: offset, symbol name, ELF type read back as a `RelocKind`, addend.
    pub relocs: Vec<encode::Relocation>,
    /// The text offset of the global `beamc_xret` definition, read from the symbol table (its
    /// section's bytes checked to be `.text`).
    pub xret: u32,
    /// The atom names of `beamc_atom_table`, as the runtime reads them.
    pub atoms: Vec<String>,
    /// `((xentry, num_free, mod_atom), new_index)` of each local fun row, as the runtime finds them
    /// (`beamrt::program::register`).
    pub local_funs: Vec<((u32, u32, u32), u32)>,
}

/// The local fun rows behind the export table `t` (which runs to its section's end), found as the
/// runtime finds them at start-up (`beamrt::program::register`): the header's displacement leads to
/// the module rows and their blobs, the 8-aligned table after those holds the rows.
fn local_funs(t: &[u8]) -> Vec<((u32, u32, u32), u32)> {
    use beamc_core::abi_names::tables::{
        LocalFunEntry, ModuleReflectionEntry, CODE_EXPORT_FLAGS, CODE_EXPORT_LOCAL_FUNS, CODE_EXPORT_REFLECTION,
    };
    let word = |at: usize| u32::from_le_bytes(t[at..at + 4].try_into().unwrap());
    let extra = word(4);
    if extra & CODE_EXPORT_REFLECTION == 0 || extra & CODE_EXPORT_LOCAL_FUNS == 0 {
        return Vec::new();
    }
    let modules = (extra & !CODE_EXPORT_FLAGS) as usize;
    let blobs = modules + 8 + std::mem::size_of::<ModuleReflectionEntry>() * word(modules) as usize;
    let funs = (blobs + word(modules + 4) as usize).next_multiple_of(8);
    (0..word(funs) as usize)
        .map(|k| {
            let at = funs + 8 + std::mem::size_of::<LocalFunEntry>() * k;
            let w = |field: usize| word(at + field);
            (
                (
                    w(std::mem::offset_of!(LocalFunEntry, xentry)),
                    w(std::mem::offset_of!(LocalFunEntry, num_free)),
                    w(std::mem::offset_of!(LocalFunEntry, mod_atom)),
                ),
                w(std::mem::offset_of!(LocalFunEntry, new_index)),
            )
        })
        .collect()
}

/// The atom names of the atom table `t` as the runtime reads them at start-up
/// (`beamrt::program::read_atoms`, which itself takes the plain rows or the packed ones the writer
/// may turn them into, `obj_startup::pack_atoms`). First checks that every byte it reads lies in
/// `t`, so the unchecked reader stays inside the object.
fn atom_names(t: &[u8]) -> Vec<String> {
    use beamc_core::abi_names::tables::{PACKED_ATOMS, PACKED_ATOMS_DEFLATED_DIR};
    let word = |at: usize| u32::from_le_bytes(t[at..at + 4].try_into().unwrap()) as usize;
    let (count, extra) = (word(0), word(4) as u32);
    let end = match extra {
        0 => {
            let blob = 8 + 8 * count;
            (0..count).map(|k| blob + word(8 + 8 * k) + word(12 + 8 * k)).max().unwrap_or(blob)
        }
        PACKED_ATOMS => 16 + word(8) + word(12),
        PACKED_ATOMS_DEFLATED_DIR => 20 + word(8) + word(12),
        _ => panic!("atom table format {extra:#x}"),
    };
    assert!(end <= t.len(), "the atom table ({end} bytes) runs past its section ({} bytes)", t.len());
    // SAFETY: a table of one of the runtime's formats, every byte it addresses inside `t`.
    unsafe { beamrt::program::read_atoms(t.as_ptr() as usize) }
}

/// The rows `(module, function, arity, xentry)` of an export table as the runtime reads it: the
/// plain rows (24-byte `m, f, arity, text_offset, cabi, xentry`) or the
/// compact ones the writer packs them into (`CODE_EXPORT_COMPACT_ENTRIES`, `obj_startup::
/// pack_exports`: `CompactExportHeader`, the module directory `(mod_atom, first)`, then 8-byte
/// `(fun_atom << 8 | arity, xentry)` rows, module `i` owning rows `first_i..first_{i+1}`).
fn export_rows(t: &[u8]) -> Option<Vec<(u32, u32, u32, u32)>> {
    use beamc_core::abi_names::tables::CODE_EXPORT_COMPACT_ENTRIES;
    let word = |at: usize| u32::from_le_bytes(t[at..at + 4].try_into().unwrap());
    let (count, extra) = (word(0) as usize, word(4));
    if extra & CODE_EXPORT_COMPACT_ENTRIES == 0 {
        return Some(
            (0..count)
                .map(|k| {
                    let r = 8 + 24 * k;
                    (word(r), word(r + 4), word(r + 8), word(r + 20))
                })
                .collect(),
        );
    }
    let (modules, reserved) = (word(8) as usize, word(12));
    if reserved != 0 {
        return None;
    }
    let dir: Vec<(u32, usize)> = (0..modules).map(|i| (word(16 + 8 * i), word(20 + 8 * i) as usize)).collect();
    let base = 16 + 8 * modules;
    Some(
        (0..count)
            .map(|k| {
                let m = dir.iter().rev().find(|&&(_, first)| first <= k).expect("module of row").0;
                let (key, xentry) = (word(base + 8 * k), word(base + 8 * k + 4));
                (m, key >> 8, key & 0xff, xentry)
            })
            .collect(),
    )
}

pub fn read_object(obj: &[u8], target: Target) -> ObjTables {
    let u16_at = |at: usize| u16::from_le_bytes(obj[at..at + 2].try_into().unwrap()) as usize;
    let u32_at = |at: usize| u32::from_le_bytes(obj[at..at + 4].try_into().unwrap()) as usize;
    let u64_at = |at: usize| u64::from_le_bytes(obj[at..at + 8].try_into().unwrap()) as usize;
    let (shoff, shnum, shstrndx) = (u64_at(0x28), u16_at(0x3c), u16_at(0x3e));
    let sh = |i: usize| shoff + 64 * i;
    let names = u64_at(sh(shstrndx) + 0x18);
    let name = |i: usize| {
        let at = names + u32_at(sh(i));
        let end = obj[at..].iter().position(|&b| b == 0).unwrap();
        std::str::from_utf8(&obj[at..at + end]).unwrap().to_string()
    };
    let text_idx = (0..shnum).find(|&i| name(i) == ".text").expect(".text");
    let (text_off, text_size) = (u64_at(sh(text_idx) + 0x18), u64_at(sh(text_idx) + 0x20));
    let text = obj[text_off..text_off + text_size].to_vec();
    // `.rela.text`: 24-byte `Elf64_Rela` rows (offset, info = sym << 32 | type, addend), symbols
    // named through `.symtab` (24-byte `Elf64_Sym`, `st_name` first) and its string table.
    let symtab_idx = (0..shnum).find(|&i| name(i) == ".symtab").expect(".symtab");
    let (sym_off, str_idx) = (u64_at(sh(symtab_idx) + 0x18), u32_at(sh(symtab_idx) + 0x28));
    let str_off = u64_at(sh(str_idx) + 0x18);
    let sym_name = |k: usize| {
        let at = str_off + u32_at(sym_off + 24 * k);
        let end = obj[at..].iter().position(|&b| b == 0).unwrap();
        std::str::from_utf8(&obj[at..at + end]).unwrap().to_string()
    };
    let rela_idx = (0..shnum).find(|&i| name(i) == ".rela.text").expect(".rela.text");
    let (rela_off, rela_size) = (u64_at(sh(rela_idx) + 0x18), u64_at(sh(rela_idx) + 0x20));
    let relocs = (0..rela_size / 24)
        .map(|k| {
            let at = rela_off + 24 * k;
            let info = u64_at(at + 8);
            let kind = match (target, (info & 0xffff_ffff) as u32) {
                (Target::LinuxX86_64, 4) => encode::RelocKind::X86PcRel32,
                (Target::LinuxX86_64, 2) => encode::RelocKind::X86Pc32,
                (Target::LinuxX86_64, 1) | (Target::LinuxAArch64, 257) => encode::RelocKind::Abs64,
                (Target::LinuxAArch64, 283) => encode::RelocKind::AArch64Call26,
                (Target::LinuxAArch64, 275) => encode::RelocKind::AArch64AdrpPage21,
                (Target::LinuxAArch64, 277) => encode::RelocKind::AArch64AddLo12,
                (t, ty) => panic!("{t:?}: ELF relocation type {ty} in .rela.text"),
            };
            encode::Relocation {
                offset: u32::try_from(u64_at(at)).expect("offset"),
                symbol: sym_name(info >> 32),
                kind,
                addend: u64_at(at + 16) as u64 as i64,
            }
        })
        .collect();
    let found = |sym: &str| match beamc_core::encode::verify::objfile::locate(obj, sym) {
        beamc_core::encode::verify::objfile::Find::Found(l) => l,
        _ => panic!("{sym}: no unique global definition in the object"),
    };
    let sm = found(beamc_core::abi::SYM_STACKMAP_TABLE);
    // A descriptor-less object is read with neither packed nor compact stack maps
    // (`verify_object_tables`, `abi_names::desc_mode`).
    let rows = beamc_core::encode::verify::objtab::decode_stack_maps(&sm.section[sm.offset..], false, false)
        .expect("stack-map table decodes")
        .into_iter()
        .map(|r| StackMapEntry {
            pc_offset: r.pc,
            frame_size: r.frame_size,
            roots: r
                .roots
                .iter()
                .map(|&(loc, kind, slot)| StackMapRoot {
                    loc_kind: match loc {
                        0 => GcLocKind::PhysReg,
                        1 => GcLocKind::StackSlot,
                        _ => GcLocKind::SavedCsrMask,
                    },
                    root_kind: match kind {
                        0 => GcRootKind::TaggedTerm,
                        1 => GcRootKind::RawHeapPtr,
                        _ => GcRootKind::BinaryMatchBase,
                    },
                    reg_or_slot: slot,
                })
                .collect(),
        })
        .collect();
    let ex = found(beamc_core::abi::SYM_EXPORT_TABLE);
    let t = &ex.section[ex.offset..];
    let exports = export_rows(t);
    let at = found(beamc_core::abi::SYM_ATOM_TABLE);
    let atoms = atom_names(&at.section[at.offset..]);
    let xr = found(beamc_core::abi::SYM_XRET);
    assert_eq!(xr.section, text, "{target:?}: beamc_xret is defined in .text");
    let xret = u32::try_from(xr.offset).expect("xret offset");
    assert_eq!(ex.offset % 8, 0, "the export table is 8-aligned in its section");
    let local_funs = local_funs(t);
    ObjTables { text, rows, exports, relocs, xret, atoms, local_funs }
}
