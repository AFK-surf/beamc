//! The F0 sample's compiled tables as Lean literals (`proofs/BeamcProofs/Top/F0/CompiledData.lean`):
//! the certified image of `tests/fixtures/f0/f0.beam` read as `CompiledTables`
//! (`Top/ImageOf.lean`: text, stack-map rows, reduction sites, export rows, atoms, text
//! relocations), and each
//! safepoint's return address as the encode validator's walk found it (the `retAddr` witness of
//! F0 closure table row 17). The Lean file is generated here and checked byte for byte on every
//! run.
//!
//! Regenerate with `BEAMC_F0_REGEN=1 cargo test -p beamc-driver --test f0_compiled_data`.

use beamc_core::abi::{GcLocKind, GcRootKind, StackMapEntry, StackMapRoot};
use beamc_core::mach::PhysMachProgram;
use beamc_core::{beam, encode, lower_rt, mach, module_reflection, opt, ssa, witness, Target};
use std::fmt::Write;
use std::path::Path;

/// What the certified build computes for `raw`, stage by stage, as `compile_program_with` does
/// in `CERTIFIED` mode at the production ends (`crates/beamc-core/src/lib.rs`: no optimizer).
/// The selected program, the image, each function's safepoint return addresses and the
/// reduction sites.
type Stages = (PhysMachProgram, encode::CompiledProgram, Vec<Vec<u32>>, Vec<(u32, u32)>);

fn stages(raw: &[u8], target: Target) -> Stages {
    let w = witness::ProgramWitness::default();
    let mut module = beam::decode_module(raw).expect("decode");
    let (attributes, compile) = beam::take_reflection_chunks(&mut module);
    let reflection = vec![module_reflection::ModuleReflection::from_parts(&module, attributes, compile, raw)];
    let program = beam::BeamProgram { modules: vec![module] };
    let core = ssa::lift_program(&program).expect("lift");
    // Certified build: the optimizer does not run, only its IR contract check.
    opt::wf::check_program(&core).expect("wf");
    let low = lower_rt::lower_program(&core, target).expect("lower");
    let extra = module_reflection::reflected_fun_ids_for_low(&low, &reflection);
    let machp = mach::select_and_validate_mode(&low, target, &w.regalloc, &extra, true).expect("select");
    // The certified build's own tail: encoding, validation and the reflection table.
    let out = beamc_core::finish_certified(&machp, target, reflection).expect("certified tail");
    let returns = out.safepoint_rets.iter().map(|row| row.iter().map(|&(pc, _)| pc).collect()).collect();
    let sites = out.reds_sites.clone();
    (machp, out, returns, sites)
}

fn root(r: &StackMapRoot) -> String {
    let loc = match r.loc_kind {
        GcLocKind::PhysReg => "PhysReg",
        GcLocKind::StackSlot => "StackSlot",
        GcLocKind::SavedCsrMask => "SavedCsrMask",
    };
    let kind = match r.root_kind {
        GcRootKind::TaggedTerm => "TaggedTerm",
        GcRootKind::RawHeapPtr => "RawHeapPtr",
        GcRootKind::BinaryMatchBase => "BinaryMatchBase",
    };
    format!("{{ loc_kind := .{loc}, root_kind := .{kind}, reg_or_slot := {}#i16 }}", r.reg_or_slot)
}

fn roots(rs: &[StackMapRoot]) -> String {
    let items: Vec<String> = rs.iter().map(root).collect();
    format!("alloc.vec.Vec.from [{}] (by scalar_tac)", items.join(", "))
}

fn row(e: &StackMapEntry) -> String {
    format!(
        "{{ pc_offset := {}#u32, frame_size := {}#u16, roots := {} }}",
        e.pc_offset, e.frame_size, roots(&e.roots)
    )
}

/// `(module, function, arity, xentry)` of each row of the export table (`beamc_export_table`:
/// `[count, CODE_OFFSET_TABLE]` then 24-byte rows `m, f, arity, text_offset, cabi, xentry`).
fn exports(out: &encode::CompiledProgram) -> Vec<(u32, u32, u32, u32)> {
    let sym = out.symbols.iter().find(|d| d.name == beamc_core::abi::SYM_EXPORT_TABLE).expect("export table");
    let t = &out.rodata[sym.offset as usize..(sym.offset + sym.size) as usize];
    // The image holds the plain rows; only the writer packs them. So the two sides of the
    // object-vs-image comparison never go through the same decoding branch.
    let extra = u32::from_le_bytes(t[4..8].try_into().unwrap());
    assert_eq!(extra & beamc_core::abi_names::tables::CODE_EXPORT_COMPACT_ENTRIES, 0, "the image's export table is packed");
    export_rows(t).expect("the image's export table decodes")
}

/// A relocation as a Lean `Sim.Reloc` (`BeamcCore.Verify.encode.Relocation`) literal.
fn reloc(r: &encode::Relocation) -> String {
    format!(
        "{{ offset := {}#u32, symbol := {}, kind := .{:?}, addend := ({})#i64 }}",
        r.offset,
        lean_string(&r.symbol),
        r.kind,
        r.addend
    )
}

fn relocs(rs: &[encode::Relocation]) -> String {
    let items: Vec<String> = rs.iter().map(reloc).collect();
    format!("[{}]", items.join(",\n    "))
}

fn lean_string(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if c.is_ascii_graphic() || c == ' ' => o.push(c),
            c => o.push_str(&format!("\\u{:04x}", c as u32)),
        }
    }
    o.push('"');
    o
}

/// What the written object (`write_object`, ELF on both Linux targets) holds, read back from its
/// bytes alone: the code (the whole `.text` section: the writer pads the code with no-ops to
/// `TEXT_ALIGN`, and the object does not record the unpadded length), the stack-map rows (decoded by the extracted
/// `objtab::decode_stack_maps`, as `verify_object_tables` reads a descriptor-less object), and the
/// export rows (`beamc_export_table`).
struct ObjTables {
    text: Vec<u8>,
    rows: Vec<StackMapEntry>,
    /// `None`: a block-deflated compact export table (`COMPACT_EXPORT_DEFLATED_ENTRIES`), not
    /// decoded here.
    exports: Option<Vec<(u32, u32, u32, u32)>>,
    /// The `.rela.text` rows: offset, symbol name, ELF type read back as a `RelocKind`, addend.
    relocs: Vec<encode::Relocation>,
    /// The text offset of the global `beamc_xret` definition, read from the symbol table (its
    /// section's bytes checked to be `.text`).
    xret: u32,
    /// The atom names of `beamc_atom_table`, as the runtime reads them.
    atoms: Vec<String>,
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

fn read_object(obj: &[u8], target: Target) -> ObjTables {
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
    ObjTables { text, rows, exports, relocs, xret, atoms }
}

fn lean(raw: &[u8]) -> String {
    let mut s = String::new();
    s.push_str(
        "/-\nGENERATED by `crates/beamc-driver/tests/f0_compiled_data.rs` from `tests/fixtures/f0/f0.beam`;\n\
         do not edit. The test checks this file byte for byte against the compiler's output on every\n\
         run.\n\
         \n\
         `tablesF0` / `tablesF0A64`: the certified image of the F0 sample as `CompiledTables`\n\
         (`Top/ImageOf.lean`), x86-64 / AArch64. `returnsF0` / `returnsF0A64`: per selected function,\n\
         each safepoint's return address as the encode validator's walk found it\n\
         (`encode::verify::verify_encoded_safepoints`; `4294967295`: no row emitted).\n-/\n",
    );
    s.push_str("import BeamcProofs.Top.ImageOf\n\nnamespace BeamcProofs.Top.F0.CompiledData\n\n");
    s.push_str("open Aeneas Aeneas.Std beamc_core BeamcProofs.Top\n\nset_option maxRecDepth 100000\n\n");
    for (target, suffix) in [(Target::LinuxX86_64, "F0"), (Target::LinuxAArch64, "F0A64")] {
        let (_machp, out, returns, sites) = stages(raw, target);
        let certified = beamc_core::compile_program_certified(&[raw], target, &witness::ProgramWitness::default()).map(|c| c.program);
        if target == Target::LinuxX86_64 {
            let certified = certified.expect("certified build");
            assert_eq!(out.stack_maps, certified.stack_maps, "{target:?}: the stages reproduce the certified image's table");
            assert_eq!(out.text, certified.text, "{target:?}: the stages reproduce the certified image's text");
            assert_eq!(out.rodata, certified.rodata, "{target:?}: the stages reproduce the certified image's rodata");
            assert_eq!(out.atom_table, certified.atom_table, "{target:?}: the stages reproduce the certified image's atoms");
            assert_eq!(out.relocs, certified.relocs, "{target:?}: the stages reproduce the certified image's relocations");
        } else {
            // The certified build accepts only linux-x86_64; the AArch64 data are the stages'.
            assert_eq!(certified.expect_err("certified build refuses AArch64").stage, "certified");
        }
        let text: Vec<String> = out.text.iter().map(|b| format!("{b}#u8")).collect();
        let rows: Vec<String> = out.stack_maps.iter().map(row).collect();
        let sites: Vec<String> = sites.iter().map(|(a, c)| format!("({a}, {c})")).collect();
        let exps: Vec<String> = exports(&out).iter().map(|(m, f, a, x)| format!("({m}, {f}, {a}, {x})")).collect();
        let atoms: Vec<String> = out.atom_table.iter().map(|a| lean_string(a)).collect();
        writeln!(s, "/-- {target:?}: the certified image of the F0 sample. -/").unwrap();
        writeln!(s, "def tables{suffix} : CompiledTables where").unwrap();
        writeln!(s, "  text := [{}]", text.join(", ")).unwrap();
        writeln!(s, "  stackMaps := [\n    {}]", rows.join(",\n    ")).unwrap();
        writeln!(s, "  redsSites := some [{}]", sites.join(", ")).unwrap();
        writeln!(s, "  exports := some [{}]", exps.join(", ")).unwrap();
        writeln!(s, "  atoms := some [{}]", atoms.join(", ")).unwrap();
        writeln!(s, "  relocs := {}", relocs(&out.relocs)).unwrap();
        // The function table (`CompiledTables.ofProgram`: `(xentry, mod_atom, arity)` per
        // `CompiledProgram.funcs` row) and the `beamc_xret` symbol's text offset.
        let funcs: Vec<String> =
            out.funcs.iter().map(|f| format!("({}, {}, {})", f.xentry, f.mod_atom, f.arity)).collect();
        let xret = out
            .symbols
            .iter()
            .find(|y| y.name == beamc_core::abi::SYM_XRET && y.section == encode::SymSection::Text)
            .expect("beamc_xret")
            .offset;
        writeln!(s, "  funcs := [{}]", funcs.join(", ")).unwrap();
        writeln!(s, "  xret := some {xret}\n").unwrap();
        // The object the driver writes for the same image, read back from its bytes.
        let obj = beamc_driver::write_object(&out).expect("write_object");
        let back = read_object(&obj, target);
        // `F0-RUN-TRACE` field `ran`: the production driver itself (`--certified`, `compile_beams`
        // in a certified build: core `compile_program_certified` at the production ends), run on
        // the same input, writes this object, field by field (`tablesObjF0`).
        if target == Target::LinuxX86_64 {
            beamc_driver::set_certified_build(true);
            let driven = beamc_driver::compile_beams(&[raw], target, false).expect("certified driver");
            beamc_driver::set_certified_build(false);
            let written = beamc_driver::write_object(&driven).expect("write_object (driver)");
            let ran = read_object(&written, target);
            assert_eq!(ran.text, back.text, "{target:?}: the driver's object has this .text");
            assert_eq!(ran.rows, back.rows, "{target:?}: the driver's object has these stack-map rows");
            assert_eq!(ran.exports, back.exports, "{target:?}: the driver's object has these export rows");
            assert_eq!(ran.relocs, back.relocs, "{target:?}: the driver's object has these relocations");
            assert_eq!(ran.atoms, back.atoms, "{target:?}: the driver's object has these atoms");
        }
        // The object's `.text` relocations are the image's, row for row (`DriverAgrees`:
        // `obj.relocs = img.relocs ++ extra`, here with no extra rows).
        assert_eq!(back.relocs, out.relocs, "{target:?}: the object's .rela.text is the image's relocations");
        // The object's export rows, decoded from its (packed) export table, are the image's.
        assert_eq!(back.exports.as_ref(), Some(&exports(&out)), "{target:?}: the object's export rows are the image's");
        // The object's atoms, as the runtime reads them from its atom table, are the image's, name
        // for name.
        assert_eq!(back.atoms, out.atom_table, "{target:?}: the object's atoms are the image's");
        // The object's `beamc_xret` is the image's.
        assert_eq!(back.xret, xret, "{target:?}: the object's beamc_xret is the image's");
        let oatoms: Vec<String> = back.atoms.iter().map(|a| lean_string(a)).collect();
        let otext: Vec<String> = back.text.iter().map(|b| format!("{b}#u8")).collect();
        let orows: Vec<String> = back.rows.iter().map(row).collect();
        let oexps = match &back.exports {
            Some(rows) => format!(
                "some [{}]",
                rows.iter().map(|(m, f, a, x)| format!("({m}, {f}, {a}, {x})")).collect::<Vec<_>>().join(", ")
            ),
            None => String::from("none"),
        };
        writeln!(s, "/-- {target:?}: the object `write_object` writes for that image, read back from its bytes")
            .unwrap();
        writeln!(s, "(the whole `.text` section, decoded stack-map rows, export rows decoded from the packed").unwrap();
        writeln!(s, "export table, the atoms as the runtime reads them). `none`: not read back. The reduction sites").unwrap();
        writeln!(s, "are not object data (the validated layout's, a model annotation), nor is the function table").unwrap();
        writeln!(s, "(`Image.funcs`, the image's: `RunData.objF0`); `xret` is the `beamc_xret` symbol's offset. -/").unwrap();
        writeln!(s, "def tablesObj{suffix} : CompiledTables where").unwrap();
        writeln!(s, "  text := [{}]", otext.join(", ")).unwrap();
        writeln!(s, "  stackMaps := [\n    {}]", orows.join(",\n    ")).unwrap();
        writeln!(s, "  redsSites := none").unwrap();
        writeln!(s, "  exports := {oexps}").unwrap();
        writeln!(s, "  atoms := some [{}]", oatoms.join(", ")).unwrap();
        writeln!(s, "  relocs := {}", relocs(&back.relocs)).unwrap();
        writeln!(s, "  xret := some {}\n", back.xret).unwrap();
        let rets: Vec<String> = returns
            .iter()
            .map(|r| format!("[{}]", r.iter().map(|a| a.to_string()).collect::<Vec<_>>().join(", ")))
            .collect();
        writeln!(s, "/-- {target:?}: per selected function, each safepoint's return address. -/").unwrap();
        writeln!(s, "def returns{suffix} : List (List Nat) := [{}]\n", rets.join(", ")).unwrap();
    }
    s.push_str("end BeamcProofs.Top.F0.CompiledData\n");
    s
}

/// `beamc_driver::set_certified_build` is process-global and the two tests of this file run in
/// parallel threads: each holds this lock for its whole run.
static CERTIFIED_BUILD: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[test]
fn f0_compiled_data_is_the_compilers_output() {
    let _one = CERTIFIED_BUILD.lock().unwrap_or_else(|e| e.into_inner());
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let raw = std::fs::read(root.join("tests/fixtures/f0/f0.beam")).expect("f0.beam");
    let generated = lean(&raw);
    let path = root.join("proofs/BeamcProofs/Top/F0/CompiledData.lean");
    if std::env::var_os("BEAMC_F0_REGEN").is_some() {
        std::fs::write(&path, &generated).expect("write");
    }
    let on_disk = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(
        on_disk == generated,
        "{} is stale: regenerate with BEAMC_F0_REGEN=1 cargo test -p beamc-driver --test f0_compiled_data",
        path.display()
    );
}

/// `alloc.vec.Vec.from [..] (by scalar_tac)` of the Lean literals `items`.
fn vec(items: &[String]) -> String {
    format!("alloc.vec.Vec.from [{}] (by scalar_tac)", items.join(", "))
}

fn bytes(bs: &[u8]) -> String {
    vec(&bs.iter().map(|b| format!("{b}#u8")).collect::<Vec<_>>())
}

/// A `DefinedSymbol` as a Lean `encode.DefinedSymbol` literal.
fn symbol(y: &encode::DefinedSymbol) -> String {
    format!(
        "{{ «name» := {}, «section» := .{:?}, offset := {}#u32, size := {}#u32, global := {}, is_func := {} }}",
        lean_string(&y.name),
        y.section,
        y.offset,
        y.size,
        y.global,
        y.is_func
    )
}

/// The object's data view (`objfile::data_view`, the `CompiledProgram` the literal checks read
/// from the written object, `Image.litProg`) as a Lean `encode.CompiledProgram` literal. Only the
/// fields `data_view` fills: the others are empty there, asserted here.
fn view(v: &encode::CompiledProgram) -> String {
    assert!(v.atom_table.is_empty() && v.text.is_empty() && v.funcs.is_empty() && v.stack_maps.is_empty());
    assert!(v.pcln.is_empty() && v.reflection_atoms.is_empty() && v.reds_sites.is_empty());
    assert!(v.step_addrs.is_empty() && v.safepoint_rets.is_empty());
    let rel = |rs: &[encode::Relocation]| vec(&rs.iter().map(reloc).collect::<Vec<_>>());
    let syms: Vec<String> = v.symbols.iter().map(symbol).collect();
    let mut s = String::new();
    writeln!(s, "  target := .{:?}", v.target).unwrap();
    writeln!(s, "  atom_table := alloc.vec.Vec.new String").unwrap();
    writeln!(s, "  text := alloc.vec.Vec.new Std.U8").unwrap();
    writeln!(s, "  relocs := {}", rel(&v.relocs)).unwrap();
    writeln!(s, "  funcs := alloc.vec.Vec.new encode.CompiledFunc").unwrap();
    writeln!(s, "  rodata := {}", bytes(&v.rodata)).unwrap();
    writeln!(s, "  relro := {}", bytes(&v.relro)).unwrap();
    writeln!(s, "  literal_bss_size := {}#u32", v.literal_bss_size).unwrap();
    writeln!(s, "  relro_relocs := {}", rel(&v.relro_relocs)).unwrap();
    writeln!(s, "  symbols := alloc.vec.Vec.from [\n    {}] (by scalar_tac)", syms.join(",\n    ")).unwrap();
    writeln!(s, "  stack_maps := alloc.vec.Vec.new beamc_core.abi.StackMapEntry").unwrap();
    writeln!(s, "  pcln := alloc.vec.Vec.new beamc_core.abi.PclnEntry").unwrap();
    writeln!(s, "  reflection_atoms := alloc.vec.Vec.new String").unwrap();
    writeln!(s, "  reds_sites := alloc.vec.Vec.new (Std.U32 × Std.U32)").unwrap();
    writeln!(s, "  step_addrs := alloc.vec.Vec.new (alloc.vec.Vec Std.U32)").unwrap();
    writeln!(s, "  safepoint_rets := alloc.vec.Vec.new (alloc.vec.Vec (Std.U32 × Bool))").unwrap();
    s
}

/// The F0L sample (`tests/fixtures/f0lit/f0lit.beam`: `f() -> {ok, 42}.`, one literal tuple) on
/// x86-64: the certified image's tables, the written object's tables read back from its bytes, and
/// the object's data view (`Image.litProg`, whose symbols `Image.dataSyms` reads). The witness of
/// `LINK-DATA` on an object with a non-empty literal table (`Top/LinkDataWitness.lean`).
fn lean_lit(raw: &[u8]) -> String {
    let target = Target::LinuxX86_64;
    let mut s = String::new();
    s.push_str(
        "/-\nGENERATED by `crates/beamc-driver/tests/f0_compiled_data.rs` from `tests/fixtures/f0lit/f0lit.beam`;\n\
         do not edit. The test checks this file byte for byte against the compiler's output on every\n\
         run.\n\
         \n\
         The F0L sample (`f() -> {ok, 42}.`: one literal tuple) on x86-64. `tablesF0L`: the certified\n\
         image as `CompiledTables` (`Top/ImageOf.lean`). `tablesObjF0L`: the object `write_object`\n\
         writes for it, read back from its bytes, as for `tablesObjF0`. `viewObjF0L`: that object's\n\
         data view (`encode::verify::objfile::data_view`, `Image.litProg`): its `.rodata`,\n\
         `.data.rel.ro` and their relocations, the literal `.bss` size and every defined symbol.\n-/\n",
    );
    s.push_str("import BeamcProofs.Top.ImageOf\n\nnamespace BeamcProofs.Top.F0.CompiledDataLit\n\n");
    s.push_str("open Aeneas Aeneas.Std beamc_core BeamcProofs.Top BeamcCore.Verify\n\nset_option maxRecDepth 100000\n\n");
    let (_machp, out, _returns, sites) = stages(raw, target);
    let certified =
        beamc_core::compile_program_certified(&[raw], target, &witness::ProgramWitness::default()).expect("certified build").program;
    assert_eq!(out.text, certified.text, "the stages reproduce the certified image's text");
    assert_eq!(out.rodata, certified.rodata, "the stages reproduce the certified image's rodata");
    assert_eq!(out.symbols, certified.symbols, "the stages reproduce the certified image's symbols");
    assert_eq!(out.relocs, certified.relocs, "the stages reproduce the certified image's relocations");
    assert!(
        out.symbols.iter().any(|y| y.name.starts_with("beamc_lit_") && y.section == encode::SymSection::Rodata),
        "the image has a literal symbol"
    );
    let text: Vec<String> = out.text.iter().map(|b| format!("{b}#u8")).collect();
    let rows: Vec<String> = out.stack_maps.iter().map(row).collect();
    let sites: Vec<String> = sites.iter().map(|(a, c)| format!("({a}, {c})")).collect();
    let exps: Vec<String> = exports(&out).iter().map(|(m, f, a, x)| format!("({m}, {f}, {a}, {x})")).collect();
    let atoms: Vec<String> = out.atom_table.iter().map(|a| lean_string(a)).collect();
    let funcs: Vec<String> = out.funcs.iter().map(|f| format!("({}, {}, {})", f.xentry, f.mod_atom, f.arity)).collect();
    let xret = out
        .symbols
        .iter()
        .find(|y| y.name == beamc_core::abi::SYM_XRET && y.section == encode::SymSection::Text)
        .expect("beamc_xret")
        .offset;
    writeln!(s, "/-- LinuxX86_64: the certified image of the F0L sample. -/").unwrap();
    writeln!(s, "def tablesF0L : CompiledTables where").unwrap();
    writeln!(s, "  text := [{}]", text.join(", ")).unwrap();
    writeln!(s, "  stackMaps := [\n    {}]", rows.join(",\n    ")).unwrap();
    writeln!(s, "  redsSites := some [{}]", sites.join(", ")).unwrap();
    writeln!(s, "  exports := some [{}]", exps.join(", ")).unwrap();
    writeln!(s, "  atoms := some [{}]", atoms.join(", ")).unwrap();
    writeln!(s, "  relocs := {}", relocs(&out.relocs)).unwrap();
    writeln!(s, "  funcs := [{}]", funcs.join(", ")).unwrap();
    writeln!(s, "  xret := some {xret}\n").unwrap();
    // The object the production driver writes (`--certified`), read back from its bytes.
    let obj = beamc_driver::write_object(&out).expect("write_object");
    beamc_driver::set_certified_build(true);
    let driven = beamc_driver::compile_beams(&[raw], target, false).expect("certified driver");
    beamc_driver::set_certified_build(false);
    let written = beamc_driver::write_object(&driven).expect("write_object (driver)");
    let back = read_object(&written, target);
    let mine = read_object(&obj, target);
    assert_eq!(back.text, mine.text, "the driver's object has this .text");
    assert_eq!(back.rows, mine.rows, "the driver's object has these stack-map rows");
    assert_eq!(back.exports, mine.exports, "the driver's object has these export rows");
    assert_eq!(back.relocs, mine.relocs, "the driver's object has these relocations");
    assert_eq!(back.atoms, mine.atoms, "the driver's object has these atoms");
    assert_eq!(back.atoms, out.atom_table, "the object's atoms are the image's");
    assert_eq!(back.exports.as_ref(), Some(&exports(&out)), "the object's export rows are the image's");
    let dv = beamc_core::encode::verify::objfile::data_view(&written).expect("the object's data view");
    assert_eq!(
        beamc_core::encode::verify::objfile::data_view(&obj).expect("data view").data,
        dv.data,
        "the driver's object has this data view"
    );
    let dv = dv.data;
    assert!(
        dv.symbols.iter().any(|y| y.name.starts_with("beamc_lit_") && y.section == encode::SymSection::Rodata),
        "the object's data view has a literal symbol"
    );
    let oatoms: Vec<String> = back.atoms.iter().map(|a| lean_string(a)).collect();
    let otext: Vec<String> = back.text.iter().map(|b| format!("{b}#u8")).collect();
    let orows: Vec<String> = back.rows.iter().map(row).collect();
    let oexps = match &back.exports {
        Some(rows) => format!(
            "some [{}]",
            rows.iter().map(|(m, f, a, x)| format!("({m}, {f}, {a}, {x})")).collect::<Vec<_>>().join(", ")
        ),
        None => String::from("none"),
    };
    writeln!(s, "/-- LinuxX86_64: the object the certified driver writes for the F0L sample, read back from its").unwrap();
    writeln!(s, "bytes, as `tablesObjF0`. -/").unwrap();
    writeln!(s, "def tablesObjF0L : CompiledTables where").unwrap();
    writeln!(s, "  text := [{}]", otext.join(", ")).unwrap();
    writeln!(s, "  stackMaps := [\n    {}]", orows.join(",\n    ")).unwrap();
    writeln!(s, "  redsSites := none").unwrap();
    writeln!(s, "  exports := {oexps}").unwrap();
    writeln!(s, "  atoms := some [{}]", oatoms.join(", ")).unwrap();
    writeln!(s, "  relocs := {}", relocs(&back.relocs)).unwrap();
    writeln!(s, "  xret := some {}\n", back.xret).unwrap();
    writeln!(s, "/-- LinuxX86_64: that object's data view (`objfile::data_view`). -/").unwrap();
    writeln!(s, "def viewObjF0L : encode.CompiledProgram where").unwrap();
    s.push_str(&view(&dv));
    s.push_str("\nend BeamcProofs.Top.F0.CompiledDataLit\n");
    s
}

#[test]
fn f0lit_compiled_data_is_the_compilers_output() {
    let _one = CERTIFIED_BUILD.lock().unwrap_or_else(|e| e.into_inner());
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let raw = std::fs::read(root.join("tests/fixtures/f0lit/f0lit.beam")).expect("f0lit.beam");
    let generated = lean_lit(&raw);
    let path = root.join("proofs/BeamcProofs/Top/F0/CompiledDataLit.lean");
    if std::env::var_os("BEAMC_F0_REGEN").is_some() {
        std::fs::write(&path, &generated).expect("write");
    }
    let on_disk = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(
        on_disk == generated,
        "{} is stale: regenerate with BEAMC_F0_REGEN=1 cargo test -p beamc-driver --test f0_compiled_data",
        path.display()
    );
}
