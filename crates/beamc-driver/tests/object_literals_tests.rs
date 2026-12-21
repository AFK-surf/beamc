//! `LIT-SYMS-POST-GLUE`: a certified `write_object_with` checks the literal areas and literal
//! symbols of the written object (`objfile::data_view`) against the snapshot of the image as
//! compiled (`objlits::snapshot`, before startup glue and symbol pruning; here
//! `snapshot_for_test`, as the fixtures are programs the certified build refuses). The object as written
//! passes; each way of making the linked program read a literal other than the image's is
//! rejected. One test: programs are compiled first, then objects are written with the
//! process-wide certified switch on (a certified build writes the literal stream as encoded).

use beamc_core::encode::verify::objfile::data_view;
use beamc_core::encode::verify::objlits::{snapshot_for_test as snapshot, verify_object_literals};
use beamc_core::encode::CompiledProgram;
use beamc_core::{CertifiedProgram, Target};
use beamc_driver::CertifiedImage;
use std::path::Path;

fn fixtures() -> Vec<Vec<u8>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let clbg = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures");
    let mut raws: Vec<Vec<u8>> = ["arith.beam", "data_ops.beam", "native_rec.beam", "proc_ring.beam"]
        .iter()
        .map(|n| std::fs::read(root.join(n)).expect("fixture"))
        .collect();
    // OTP modules with many pointer literals.
    for n in ["otp29/lists.beam", "otp29/io_lib.beam", "otp29/io_lib_format.beam"] {
        raws.push(std::fs::read(clbg.join(n)).expect("clbg fixture"));
    }
    raws
}

/// The fixture program for `target` and the copy of it as compiled; with startup
/// glue (added after the copy) when `glue`, pruned symbols when `prune`.
fn program(target: Target, glue: bool, prune: bool) -> (CompiledProgram, CertifiedImage) {
    let raws = fixtures();
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let (mut p, image) = as_compiled(beamc_driver::compile_beams(&refs, target, true).expect("build"));
    if glue {
        let x = beamc_driver::entry_xentry_symbol(&p, "arith", "fib", 1).expect("entry");
        beamc_driver::append_entry_glue(&mut p, &x, 1).expect("glue");
    }
    if prune {
        beamc_driver::obj_elf::prune_executable_symbols(&mut p);
    }
    (p, image)
}

/// `program` with the copy a certified build would keep of it.
fn as_compiled(program: CompiledProgram) -> (CompiledProgram, CertifiedImage) {
    let literals = snapshot(&program).expect("snapshot");
    CertifiedImage::split(CertifiedProgram { program, literals })
}

fn u16_at(b: &[u8], at: usize) -> usize {
    usize::from(u16::from_le_bytes(b[at..at + 2].try_into().unwrap()))
}
fn u32_at(b: &[u8], at: usize) -> usize {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap()) as usize
}
fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

/// The parts of an ELF64 object the mutations edit.
struct Elf {
    /// `(name, header offset)` of each section.
    sections: Vec<(String, usize)>,
    /// `(name, entry offset, st_name, shndx)` of each symbol.
    syms: Vec<(String, usize, u32, usize)>,
}

fn cstr(b: &[u8], at: usize) -> String {
    let end = at + b[at..].iter().position(|&c| c == 0).unwrap();
    String::from_utf8(b[at..end].to_vec()).unwrap()
}

fn elf(obj: &[u8]) -> Elf {
    let shoff = u64_at(obj, 0x28) as usize;
    let shnum = u16_at(obj, 0x3c);
    let shstr = shoff + u16_at(obj, 0x3e) * 64;
    let str_base = u64_at(obj, shstr + 0x18) as usize;
    let sections: Vec<(String, usize)> =
        (0..shnum).map(|i| (cstr(obj, str_base + u32_at(obj, shoff + i * 64)), shoff + i * 64)).collect();
    let symtab = sections.iter().find(|s| s.0 == ".symtab").unwrap().1;
    let strtab = shoff + u32_at(obj, symtab + 0x28) * 64;
    let (sym_off, sym_size) = (u64_at(obj, symtab + 0x18) as usize, u64_at(obj, symtab + 0x20) as usize);
    let str_off = u64_at(obj, strtab + 0x18) as usize;
    let syms = (0..sym_size / 24)
        .map(|k| {
            let e = sym_off + k * 24;
            let n = u32_at(obj, e) as u32;
            (cstr(obj, str_off + n as usize), e, n, u16_at(obj, e + 6))
        })
        .collect();
    Elf { sections, syms }
}

impl Elf {
    fn section(&self, name: &str) -> usize {
        self.sections.iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("{name}")).1
    }
    fn sym(&self, name: &str) -> &(String, usize, u32, usize) {
        self.syms.iter().find(|s| s.0 == name).unwrap_or_else(|| panic!("{name}"))
    }
    /// Symbol indices the relocations of `rela` reference.
    fn referenced(&self, obj: &[u8], rela: &str) -> Vec<usize> {
        let sh = self.section(rela);
        let (off, size) = (u64_at(obj, sh + 0x18) as usize, u64_at(obj, sh + 0x20) as usize);
        (0..size / 24).map(|k| u32_at(obj, off + k * 24 + 12)).collect()
    }
}

fn is_lit(name: &str) -> bool {
    name.strip_prefix("beamc_lit_").is_some_and(|d| !d.is_empty() && d.bytes().all(|c| c.is_ascii_digit()))
}

/// The stdlib program (OTP, when installed): large enough that the writer repacks the line and
/// stack-map tables in front of the literal area.
fn stdlib() -> Option<(CompiledProgram, CertifiedImage, u32)> {
    let home = std::env::var_os("HOME")?;
    let ebin = Path::new(&home).join(".cache/shelf/otp-29.1.2/erlang/lib/stdlib-8.1.1/ebin");
    let Ok(rd) = std::fs::read_dir(&ebin) else {
        eprintln!("no OTP stdlib at {}; the moved-area case is skipped", ebin.display());
        return None;
    };
    let mut files: Vec<std::path::PathBuf> =
        rd.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "beam")).collect();
    files.sort();
    let raws: Vec<Vec<u8>> = files.iter().map(|f| std::fs::read(f).expect("read")).collect();
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let (mut p, image) = as_compiled(beamc_driver::compile_beams(&refs, Target::LinuxX86_64, true).expect("stdlib build"));
    let pure = p.symbols.iter().find(|s| s.name == "beamc_pure_literals").expect("area").offset;
    let x = beamc_driver::entry_xentry_symbol(&p, "lists", "reverse", 1).expect("entry");
    beamc_driver::append_entry_glue(&mut p, &x, 1).expect("glue");
    beamc_driver::obj_elf::prune_executable_symbols(&mut p);
    Some((p, image, pure))
}

#[test]
fn certified_object_literals() {
    // Compile everything first (the certified switch would route compilation through core's
    // certified build), then write certified objects.
    let mut clean = Vec::new();
    for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
        for (glue, prune) in [(false, false), (true, false), (true, true)] {
            clean.push((target, glue, prune, program(target, glue, prune)));
        }
    }
    let (mac, macimage) = program(Target::MacOSAArch64, false, false);
    let (mutated, mimage) = program(Target::LinuxX86_64, true, false);
    let big = stdlib();
    let mobj = beamc_driver::write_object(&mac).expect("Mach-O object");
    beamc_driver::set_certified_build(true);

    // The written objects pass, on both ELF targets, plain, with startup glue, and pruned.
    for (target, glue, prune, (p, image)) in &clean {
        let obj = beamc_driver::write_object_with(p, Some(image)).expect("certified object");
        verify_object_literals(image.literals(), &obj).expect("clean object");
        let v = data_view(&obj).expect("ELF view");
        assert!(v.data.symbols.iter().any(|s| is_lit(&s.name)), "{target:?} glue {glue} prune {prune}: literal symbols");
        assert!(v.outside.iter().all(|n| !is_lit(n)), "{target:?}: no literal reference leaves the object");
    }

    // The writer moved the literal area (stdlib): the comparison is area-relative.
    if let Some((p, image, image_pure)) = &big {
        let obj = beamc_driver::write_object_with(p, Some(image)).expect("stdlib certified object");
        let v = data_view(&obj).expect("ELF view");
        let object_pure = v.data.symbols.iter().find(|s| s.name == "beamc_pure_literals").expect("area").offset;
        eprintln!("stdlib: beamc_pure_literals at {image_pure} in the image, {object_pure} in the object");
        assert_ne!(object_pure, *image_pure, "the writer moved the literal area");
    }

    // A Mach-O object has no ELF view: the literal check rejects it, for an ELF snapshot and for
    // the Mach-O image's own (no target skips the check), and a certified write of a Mach-O
    // image fails.
    assert!(data_view(&mobj).is_none());
    assert!(verify_object_literals(mimage.literals(), &mobj).is_err());
    assert!(verify_object_literals(macimage.literals(), &mobj).is_err());
    assert!(beamc_driver::write_object_with(&mac, Some(&macimage)).is_err(), "a certified Mach-O object is refused");

    // Each mutation of a written x86-64 object (startup glue, unpruned) is rejected.
    let p = &mutated;
    let snap = mimage.literals();
    let obj = beamc_driver::write_object_with(p, Some(&mimage)).expect("object");
    let e = elf(&obj);
    let referenced = e.referenced(&obj, ".rela.text");
    let lit_ix: Vec<usize> = (0..e.syms.len()).filter(|&i| is_lit(&e.syms[i].0)).collect();
    assert!(lit_ix.len() >= 2, "fixture has literal symbols");
    let reffed = *lit_ix.iter().find(|i| referenced.contains(i)).expect("a referenced literal symbol");
    let other = *lit_ix.iter().find(|&&i| i != reffed).unwrap();
    let mut cases: Vec<(&str, Vec<u8>)> = Vec::new();

    // 1. A literal symbol moved by 8 bytes.
    let mut m = obj.clone();
    let at = e.syms[reffed].1 + 8;
    let v = u64_at(&m, at) + 8;
    m[at..at + 8].copy_from_slice(&v.to_le_bytes());
    cases.push(("literal symbol moved", m));

    // 2. A byte of the read-only literal area changed.
    let pure = e.sym("beamc_pure_literals");
    let rodata = e.section(".rodata");
    let size = u64_at(&obj, pure.1 + 16) as usize;
    assert!(size > 0);
    let byte = u64_at(&obj, rodata + 0x18) as usize + u64_at(&obj, pure.1 + 8) as usize + size / 2;
    let mut m = obj.clone();
    m[byte] ^= 0x10;
    cases.push(("literal area byte", m));

    // 3. A referenced literal symbol made undefined (the linker would resolve it elsewhere).
    let mut m = obj.clone();
    let at = e.syms[reffed].1 + 6;
    m[at..at + 2].copy_from_slice(&0u16.to_le_bytes());
    cases.push(("referenced literal undefined", m));

    // 4. A second symbol with the same literal name.
    let mut m = obj.clone();
    let at = e.syms[other].1;
    m[at..at + 4].copy_from_slice(&e.syms[reffed].2.to_le_bytes());
    cases.push(("literal symbol repeated", m));

    // 5. A `.text` symbol named `beamc_pure_literals`.
    let text_ix = e.section(".text");
    let text_shndx = e.sections.iter().position(|s| s.1 == text_ix).unwrap();
    let t = e.syms.iter().find(|s| s.3 == text_shndx && !s.0.is_empty()).expect("a .text symbol");
    let mut m = obj.clone();
    m[t.1..t.1 + 4].copy_from_slice(&pure.2.to_le_bytes());
    cases.push(("area name in .text", m));

    // 6. The addend of the header's `ro_base` relocation.
    let rela = e.section(".rela.data.rel.ro");
    let (off, size) = (u64_at(&obj, rela + 0x18) as usize, u64_at(&obj, rela + 0x20) as usize);
    let pure_ix = e.syms.iter().position(|s| s.0 == "beamc_pure_literals").unwrap();
    let r = (0..size / 24).map(|k| off + k * 24).find(|&r| u32_at(&obj, r + 12) == pure_ix).expect("ro_base relocation");
    let mut m = obj.clone();
    let a = u64_at(&m, r + 16).wrapping_add(8);
    m[r + 16..r + 24].copy_from_slice(&a.to_le_bytes());
    cases.push(("ro_base addend", m));

    // 7. Mach-O bytes: above.

    // 8. A referenced literal symbol made weak (another link input's strong definition would win).
    let mut m = obj.clone();
    let at = e.syms[reffed].1 + 4;
    m[at] = (2 << 4) | (m[at] & 0xf);
    cases.push(("weak literal symbol", m));

    // 9. `beamc_pure_literals` made GNU-unique.
    let mut m = obj.clone();
    let at = pure.1 + 4;
    m[at] = (10 << 4) | (m[at] & 0xf);
    cases.push(("unique area symbol", m));

    // 10. `.rela.data.rel.ro` applied to `.rodata` instead (`sh_info`).
    let rodata_ix = e.sections.iter().position(|s| s.1 == rodata).unwrap() as u32;
    let mut m = obj.clone();
    m[rela + 0x2c..rela + 0x30].copy_from_slice(&rodata_ix.to_le_bytes());
    cases.push(("relro relocations aimed at .rodata", m));

    // 11. A relocation section the view does not read (`.strtab` retyped `SHT_REL`).
    let strtab = e.section(".strtab");
    let mut m = obj.clone();
    m[strtab + 4..strtab + 8].copy_from_slice(&9u32.to_le_bytes());
    cases.push(("unread SHT_REL section", m));

    // 12–15. `.rodata`'s flags: not allocated, mergeable, in a group, excluded.
    let flags = u64_at(&obj, rodata + 8);
    for (what, f) in [
        ("rodata not SHF_ALLOC", flags & !0x2),
        ("rodata SHF_MERGE", flags | 0x10),
        ("rodata SHF_GROUP", flags | 0x200),
        ("rodata SHF_EXCLUDE", flags | 0x8000_0000),
    ] {
        let mut m = obj.clone();
        m[rodata + 8..rodata + 16].copy_from_slice(&f.to_le_bytes());
        cases.push((what, m));
    }

    // 16. `.bss.beamc_literals` made mergeable.
    if let Some(b) = e.sections.iter().find(|s| s.0 == ".bss.beamc_literals").map(|s| s.1) {
        let mut m = obj.clone();
        let f = u64_at(&obj, b + 8) | 0x10;
        m[b + 8..b + 16].copy_from_slice(&f.to_le_bytes());
        cases.push(("literal bss SHF_MERGE", m));
    }

    // 17. Not a relocatable object (`e_type` = `ET_EXEC`).
    let mut m = obj.clone();
    m[0x10..0x12].copy_from_slice(&2u16.to_le_bytes());
    cases.push(("ET_EXEC", m));

    let rejected: Vec<bool> = cases.iter().map(|(_, m)| verify_object_literals(snap, m).is_err()).collect();
    // A certified write without the snapshot is refused (never a snapshot of a changed image).
    let fallback = beamc_driver::write_object(p);
    beamc_driver::set_certified_build(false);
    for ((what, _), r) in cases.iter().zip(&rejected) {
        assert!(r, "{what}: accepted");
    }
    assert!(fallback.is_err_and(|e| e.contains("no copy of the image")));
}
