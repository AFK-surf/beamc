//! `verify_object_code` (V1.7d-b): the code section of the object the driver writes is the
//! validated program's code (plus the writer's no-op padding), its code relocations are the
//! validated relocations one for one, and the validated global code symbols are at their
//! offsets; for every repository fixture on every native target, plain and with startup glue
//! (checked against the pre-glue program). A changed byte, relocation or symbol is reported as
//! the first mismatch.

use beamc_core::encode::verify::objcode::{verify_object_code, verify_object_code_appended, CodeMismatch};
use beamc_core::encode::verify::objdata::{verify_object_data, verify_object_data_appended, DataMismatch};
use beamc_core::encode::{RelocKind, SymSection};
use beamc_core::Target;
use std::path::{Path, PathBuf};

const TARGETS: [Target; 3] = [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];

fn corpus() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut dirs = vec![root.join("tests/fixtures"), root.join("crates/beamc-driver/tests")];
    let mut files = Vec::new();
    while let Some(d) = dirs.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "beam") {
                files.push(p);
            }
        }
    }
    files.sort();
    let mut seen = std::collections::BTreeSet::new();
    files.retain(|p| seen.insert(p.file_name().map(|n| n.to_os_string())));
    files
}

/// `p` with the startup glue of its `main/0` or `main/1` and the executable symbol pruning.
fn glued(p: &beamc_core::encode::CompiledProgram, module: &str) -> Option<beamc_core::encode::CompiledProgram> {
    for arity in [0u16, 1] {
        let Ok(x) = beamc_driver::entry_xentry_symbol(p, module, "main", arity) else { continue };
        let mut g = p.clone();
        beamc_driver::append_entry_glue(&mut g, &x, arity).ok()?;
        beamc_driver::obj_elf::prune_executable_symbols(&mut g);
        return Some(g);
    }
    None
}

#[test]
fn written_code_matches_the_validated_program() {
    let (mut plain, mut glue) = (0usize, 0usize);
    let mut failures = Vec::new();
    for file in corpus() {
        let raw = std::fs::read(&file).expect("read");
        let module = file.file_stem().and_then(|s| s.to_str()).unwrap_or_default().to_string();
        for target in TARGETS {
            let Ok(p) = beamc_driver::compile_beams(&[&raw], target, true) else { continue };
            let obj = beamc_driver::write_object(&p).expect("object");
            match (verify_object_code(&p, &obj), verify_object_data(&p, &obj)) {
                (Ok(()), Ok(())) => plain += 1,
                r => failures.push(format!("{target:?} {}: {r:?}", file.display())),
            }
            let Some(g) = glued(&p, &module) else { continue };
            let obj = beamc_driver::write_object_glued(&g, &p).expect("glued object");
            match (
                verify_object_code(&g, &obj),
                verify_object_code_appended(&p, &obj),
                verify_object_data(&g, &obj),
                verify_object_data_appended(&p, &obj),
            ) {
                (Ok(()), Ok(()), Ok(()), Ok(())) => glue += 1,
                r => failures.push(format!("{target:?} {} (glued): {r:?}", file.display())),
            }
            if let Err(e) = beamc_core::encode::verify::objtab::verify_object_tables(&g, Some(&p), &obj) {
                failures.push(format!("{target:?} {} (glued, verify_object_tables): {}", file.display(), e.message));
            }
            // The glue appended code: the pre-glue program is not the whole code section.
            if verify_object_code(&p, &obj).is_ok() {
                failures.push(format!("{target:?} {} (glued): pre-glue program accepted exactly", file.display()));
            }
        }
    }
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
    assert!(plain >= 300, "too few objects checked: {plain}");
    assert!(glue >= 30, "too few glued objects checked: {glue}");
    eprintln!("checked {plain} plain and {glue} glued objects");
}

/// ELF64 section header `i` of `obj`: `(sh_type, sh_flags, sh_offset, sh_size, sh_info)`.
fn elf_section(obj: &[u8], i: usize) -> (u32, u64, usize, usize, usize) {
    let u32_at = |at: usize| u32::from_le_bytes(obj[at..at + 4].try_into().unwrap());
    let u64_at = |at: usize| u64::from_le_bytes(obj[at..at + 8].try_into().unwrap());
    let h = u64_at(0x28) as usize + i * 64;
    (u32_at(h + 4), u64_at(h + 8), u64_at(h + 0x18) as usize, u64_at(h + 0x20) as usize, u32_at(h + 0x2c) as usize)
}

/// `(file offset, size)` of the ELF code section (the executable one) and the file offset of its
/// `.rela` section.
fn elf_code(obj: &[u8]) -> (usize, usize, usize) {
    let shnum = u16::from_le_bytes([obj[0x3c], obj[0x3d]]) as usize;
    let text = (0..shnum).find(|&i| elf_section(obj, i).1 & 0x4 != 0).expect("code section");
    let rela = (0..shnum)
        .find(|&i| elf_section(obj, i).0 == 4 && elf_section(obj, i).4 == text)
        .expect("code rela");
    let (_, _, off, size, _) = elf_section(obj, text);
    (off, size, elf_section(obj, rela).2)
}

#[test]
fn mismatches_name_the_first_difference() {
    let raw = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam")).expect("f0");
    for target in TARGETS {
        let p = beamc_driver::compile_beams(&[&raw], target, true).expect("compile");
        let obj = beamc_driver::write_object(&p).expect("object");
        assert_eq!(verify_object_code(&p, &obj), Ok(()));
        // A validated byte, relocation or symbol changed: the first difference is named.
        let k = p.text.len() / 2;
        let mut q = p.clone();
        q.text[k] ^= 0x40;
        assert_eq!(verify_object_code(&q, &obj), Err(CodeMismatch::Byte(k)), "{target:?}");
        let i = p.relocs.iter().position(|r| r.kind != RelocKind::Abs64).expect("a branch relocation");
        let mut q = p.clone();
        q.relocs[i].offset += 4;
        assert_eq!(verify_object_code(&q, &obj), Err(CodeMismatch::Reloc(i)), "{target:?}");
        let mut q = p.clone();
        q.relocs[i].symbol.push('x');
        assert_eq!(verify_object_code(&q, &obj), Err(CodeMismatch::Reloc(i)), "{target:?}");
        let mut q = p.clone();
        q.relocs.pop();
        assert_eq!(verify_object_code(&q, &obj), Err(CodeMismatch::RelocCount), "{target:?}");
        let s = p.symbols.iter().position(|d| d.global && d.section == SymSection::Text).expect("a code symbol");
        let mut q = p.clone();
        q.symbols[s].offset += 4;
        assert_eq!(verify_object_code(&q, &obj), Err(CodeMismatch::Symbol(s)), "{target:?}");
        // The written object changed.
        if target != Target::MacOSAArch64 {
            let (text, size, rela) = elf_code(&obj);
            let mut o = obj.clone();
            o[text + k] ^= 0x40;
            assert_eq!(verify_object_code(&p, &o), Err(CodeMismatch::Byte(k)), "{target:?}");
            if size > p.text.len() {
                let mut o = obj.clone();
                o[text + size - 1] ^= 0x01;
                assert_eq!(verify_object_code(&p, &o), Err(CodeMismatch::Padding(size - 1)), "{target:?}");
            }
            let mut o = obj.clone();
            o[rela + 16] ^= 0x01; // row 0 addend
            assert_eq!(verify_object_code(&p, &o), Err(CodeMismatch::Reloc(0)), "{target:?}");
        }
        // A validated table or relro byte changed.
        assert_eq!(verify_object_data(&p, &obj), Ok(()), "{target:?}");
        let a = p.symbols.iter().position(|d| d.name == beamc_core::abi::SYM_ATOM_TABLE).expect("atom table");
        let mut q = p.clone();
        q.rodata[p.symbols[a].offset as usize + 9] ^= 0x01;
        assert_eq!(verify_object_data(&q, &obj), Err(DataMismatch::Table(a, 9)), "{target:?}");
        // A relro byte outside every relocation (Mach-O stores implicit addends there).
        let free = (0..p.relro.len()).find(|&k| p.relro_relocs.iter().all(|r| !(r.offset as usize..r.offset as usize + 8).contains(&k)));
        if let Some(k) = free {
            let mut q = p.clone();
            q.relro[k] ^= 0x01;
            assert_eq!(verify_object_data(&q, &obj), Err(DataMismatch::Relro(k)), "{target:?}");
        }
        // Truncated objects fail closed, never panic.
        for cut in (0..obj.len()).step_by(37) {
            assert!(verify_object_code(&p, &obj[..cut]).is_err(), "{target:?} cut {cut}");
            assert!(verify_object_data(&p, &obj[..cut]).is_err(), "{target:?} cut {cut}");
        }
    }
}

/// The object offset of the validated table `sym` (found by its bytes after the 8-byte header).
fn table_in_object(p: &beamc_core::encode::CompiledProgram, obj: &[u8], sym: usize) -> Option<usize> {
    let d = &p.symbols[sym];
    let (s, n) = (d.offset as usize, d.size as usize);
    if n < 16 {
        return None;
    }
    let key = &p.rodata[s + 8..s + n.min(64)];
    let mut hits = obj.windows(key.len()).enumerate().filter(|(_, w)| *w == key).map(|(k, _)| k - 8);
    let at = hits.next()?;
    hits.next().is_none().then_some(at)
}

/// The object offset of the global symbol `name` (record tables are often a bare header).
fn symbol_in_object(obj: &[u8], name: &str) -> Option<usize> {
    use beamc_core::encode::verify::objfile::{locate, Find};
    let Find::Found(l) = locate(obj, name) else { return None };
    let n = l.section.len();
    let base = (0..=obj.len().checked_sub(n)?).find(|&k| obj[k..k + n] == l.section[..])?;
    Some(base + l.offset)
}

/// A changed byte of a rewritable header word (the record table's literal format, the export
/// table's reflection displacement) or of a table in a section at a non-zero address (Mach-O
/// `__const`) is rejected, on every target.
#[test]
fn changed_headers_and_placed_tables_are_rejected() {
    use beamc_core::abi::{SYM_ATOM_TABLE, SYM_EXPORT_TABLE, SYM_RECORD_TABLE};
    use beamc_core::abi_names::tables::CODE_EXPORT_REFLECTION;
    let mut seen = std::collections::BTreeSet::new();
    let (mut reflection, mut format) = (0usize, 0usize);
    for file in corpus() {
        let raw = std::fs::read(&file).expect("read");
        for (ti, target) in TARGETS.into_iter().enumerate() {
            let Ok(p) = beamc_driver::compile_beams(&[&raw], target, true) else { continue };
            let obj = beamc_driver::write_object(&p).expect("object");
            if verify_object_data(&p, &obj).is_err() {
                continue; // reported by written_code_matches_the_validated_program
            }
            let sym = |name: &str| p.symbols.iter().position(|d| d.name == name && d.section == SymSection::Rodata);
            let word = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
            // A table byte, in its section at its address: Mach-O `__const` is not at 0.
            if seen.insert((ti, "atoms")) {
                let a = sym(SYM_ATOM_TABLE).expect("atom table");
                if let Some(at) = table_in_object(&p, &obj, a) {
                    let mut o = obj.clone();
                    o[at + 9] ^= 0x01;
                    assert_eq!(verify_object_data(&p, &o), Err(DataMismatch::Table(a, 9)), "{target:?}");
                } else {
                    seen.remove(&(ti, "atoms"));
                }
            }
            if let Some(e) = sym(SYM_EXPORT_TABLE) {
                let w = word(&p.rodata, p.symbols[e].offset as usize + 4);
                if w & CODE_EXPORT_REFLECTION != 0 && !seen.contains(&(ti, "reflection")) {
                    if let Some(at) = table_in_object(&p, &obj, e) {
                        for bit in [0x08u8, 0x80] {
                            let mut o = obj.clone();
                            o[at + 4] ^= bit;
                            assert_eq!(verify_object_data(&p, &o), Err(DataMismatch::Header(e)), "{target:?} {bit:#x}");
                        }
                        seen.insert((ti, "reflection"));
                        reflection += 1;
                    }
                }
            }
            if let Some(r) = sym(SYM_RECORD_TABLE).filter(|_| !seen.contains(&(ti, "format"))) {
                if let Some(at) = symbol_in_object(&obj, SYM_RECORD_TABLE) {
                    let (w, g) = (word(&p.rodata, p.symbols[r].offset as usize + 4), word(&obj, at + 4));
                    if w != g && !seen.contains(&(ti, "format")) {
                        // The other compressed format, and the stored one: both rejected.
                        let other = if g == 3 { 4 } else { 3 };
                        for bad in [other, w, g | 0x100] {
                            let mut o = obj.clone();
                            o[at + 4..at + 8].copy_from_slice(&bad.to_le_bytes());
                            assert!(verify_object_data(&p, &o).is_err(), "{target:?} format {bad:#x}");
                        }
                        seen.insert((ti, "format"));
                        format += 1;
                    }
                }
            }
        }
    }
    for (ti, target) in TARGETS.into_iter().enumerate() {
        assert!(seen.contains(&(ti, "atoms")), "{target:?}: no atom table found");
    }
    assert!(reflection >= 1, "no object with module reflection");
    assert!(format >= 1, "no object with a compressed literal stream");
    eprintln!("reflection headers on {reflection} targets, literal formats on {format}");
}
