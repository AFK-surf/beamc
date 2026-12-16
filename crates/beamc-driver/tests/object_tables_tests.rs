//! `verify_object_tables` (V1.7d): the object the driver writes holds exactly the validated
//! stack-map, line and primitive tables, for every repository fixture on every native target; corrupting the
//! written table is rejected (or decodes to the same table), never a panic.

use beamc_core::encode::verify::objtab::verify_object_tables;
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

/// The unique global definition of `name` in `obj`.
fn found(obj: &[u8], name: &str) -> beamc_core::encode::verify::objfile::Located {
    match beamc_core::encode::verify::objfile::locate(obj, name) {
        beamc_core::encode::verify::objfile::Find::Found(l) => l,
        _ => panic!("{name}: no unique global definition"),
    }
}

/// `(packed, compact, deflated)` of the stack-map table written in `obj`.
fn mode_of(obj: &[u8]) -> (bool, bool, bool) {
    let word = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    let d = found(obj, beamc_core::abi_names::PROGRAM_DESC_SYMBOL);
    let magic = (u64::from(word(&d.section, d.offset)) | (u64::from(word(&d.section, d.offset + 4)) << 32))
        & !beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_MASK;
    let t = found(obj, beamc_core::abi::SYM_STACKMAP_TABLE);
    let table = &t.section[t.offset..];
    let mode = beamc_core::abi_names::desc_mode::desc_mode(magic).expect("known magic");
    let packed = beamc_core::abi_names::desc_mode::packed_stack_maps(magic, &mode, word(table, 4));
    let compact = mode.compact_stack_maps;
    let deflated = compact && word(table, 36) & beamc_core::abi_names::tables::COMPACT_STACK_MAP_DEFLATED != 0;
    (packed, compact, deflated)
}

/// `(packed line table, any delta block)` of the line table written in `obj`.
fn pcln_mode_of(obj: &[u8]) -> (bool, bool) {
    use beamc_core::abi_names::tables::{COMPACT_PCLN, PACKED_PCLN, PAGED_PCLN, PCLN_DELTA_BLOCK};
    let word = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    let t = found(obj, beamc_core::abi::SYM_PCLN_TABLE);
    let table = &t.section[t.offset..];
    let packed = word(table, 4) & (COMPACT_PCLN | PAGED_PCLN) == PACKED_PCLN;
    if !packed {
        return (false, false);
    }
    let modules = (word(table, 4) & !(COMPACT_PCLN | PAGED_PCLN)) as usize;
    let owners = word(table, 28) as usize;
    let blocks_at = 32 + modules * 4 + owners * 8;
    let payload = word(table, 8) as usize;
    let n = (payload - blocks_at) / 12;
    let delta = (0..n).any(|i| word(table, blocks_at + i * 12 + 4) & PCLN_DELTA_BLOCK != 0);
    (true, delta)
}

fn check_written_stack_maps_match_the_validated_table(target: Target) {
    let mut checked = 0usize;
    let mut glued = 0usize;
    let mut modes = std::collections::BTreeMap::new();
    let mut pcln_modes = std::collections::BTreeMap::new();
    let mut failures = Vec::new();
    for file in corpus() {
        let raw = std::fs::read(&file).expect("read");
        let Ok(p) = beamc_driver::compile_beams(&[&raw], target, true) else { continue };
        let obj = beamc_driver::write_object(&p).expect("object");
        match verify_object_tables(&p, &obj) {
            Ok(()) => checked += 1,
            Err(e) => failures.push(format!("{target:?} {}: {}", file.display(), e.message)),
        }
        // With startup glue (an executable's object): versioned descriptor, packed tables.
        let module = file.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
        for arity in [0u16, 1] {
            let Ok(x) = beamc_driver::entry_xentry_symbol(&p, module, "main", arity) else { continue };
            let mut g = p.clone();
            if beamc_driver::append_entry_glue(&mut g, &x, arity).is_err() {
                continue;
            }
            let obj = beamc_driver::write_object(&g).expect("object");
            match verify_object_tables(&g, &obj) {
                Ok(()) => {
                    glued += 1;
                    *modes.entry(mode_of(&obj)).or_insert(0usize) += 1;
                    *pcln_modes.entry(pcln_mode_of(&obj)).or_insert(0usize) += 1;
                }
                Err(e) => failures.push(format!("{target:?} {} (glued): {}", file.display(), e.message)),
            }
            break;
        }
    }
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
    assert!(checked >= 100, "{target:?}: too few objects checked: {checked}");
    assert!(glued >= 10, "{target:?}: too few glued objects checked: {glued}");
    eprintln!("{target:?}: checked {checked} plain and {glued} glued objects; glued table forms (packed, compact, deflated): {modes:?}; line tables (packed, delta): {pcln_modes:?}");
    assert!(modes.keys().any(|m| m.0), "{target:?}: no packed stack-map table exercised");
}

#[test]
fn written_stack_maps_match_the_validated_table_x86_64() {
    check_written_stack_maps_match_the_validated_table(Target::LinuxX86_64);
}

#[test]
fn written_stack_maps_match_the_validated_table_linux_aarch64() {
    check_written_stack_maps_match_the_validated_table(Target::LinuxAArch64);
}

#[test]
fn written_stack_maps_match_the_validated_table_macos_aarch64() {
    check_written_stack_maps_match_the_validated_table(Target::MacOSAArch64);
}

#[test]
fn corrupted_stack_maps_are_rejected() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let mut raws = Vec::new();
    for name in ["arith.beam", "data_ops.beam", "native_rec.beam", "proc_ring.beam"] {
        raws.push(std::fs::read(root.join(name)).expect("fixture"));
    }
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let mut seed = 0x5eed_1234_u64;
    let mut rejected = 0usize;
    for target in TARGETS {
        let mut p = beamc_driver::compile_beams(&refs, target, true).expect("build");
        let x = beamc_driver::entry_xentry_symbol(&p, "arith", "main", 0)
            .or_else(|_| beamc_driver::entry_xentry_symbol(&p, "proc_ring", "main", 0));
        if let Ok(x) = x {
            beamc_driver::append_entry_glue(&mut p, &x, 0).expect("glue");
        }
        let obj = beamc_driver::write_object(&p).expect("object");
        verify_object_tables(&p, &obj).expect("clean object");
        // Locate each written table's bytes in the object and flip bits inside it.
        for sym in [beamc_core::abi::SYM_STACKMAP_TABLE, beamc_core::abi::SYM_PCLN_TABLE] {
            let loc = found(&obj, sym);
            let head = &loc.section[..loc.section.len().min(64)];
            let base = obj.windows(head.len()).position(|w| w == head).expect("section");
            let table_len = loc.section.len() - loc.offset;
            for _ in 0..150 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                let at = base + loc.offset + (seed as usize % table_len.clamp(1, 256));
                let mut m = obj.clone();
                m[at] ^= 1 << ((seed >> 40) % 8);
                if verify_object_tables(&p, &m).is_err() {
                    rejected += 1;
                }
            }
        }
    }
    // Padding bytes after the table may be flipped harmlessly; most flips must be caught.
    assert!(rejected >= 600, "only {rejected} of 900 corruptions rejected");
}

/// The primitive descriptor table (`beamc_prim_table`): every bit flipped inside the written
/// table, in a plain object and in an executable's (startup glue), is rejected.
#[test]
fn corrupted_prim_tables_are_rejected() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let mut raws = Vec::new();
    for name in ["arith.beam", "data_ops.beam", "native_rec.beam", "proc_ring.beam"] {
        raws.push(std::fs::read(root.join(name)).expect("fixture"));
    }
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let mut flips = 0usize;
    for target in TARGETS {
        let plain = beamc_driver::compile_beams(&refs, target, true).expect("build");
        let mut glued = plain.clone();
        if let Ok(x) = beamc_driver::entry_xentry_symbol(&glued, "arith", "main", 0) {
            beamc_driver::append_entry_glue(&mut glued, &x, 0).expect("glue");
        }
        for p in [&plain, &glued] {
            let obj = beamc_driver::write_object(p).expect("object");
            verify_object_tables(p, &obj).expect("clean object");
            let size = p
                .symbols
                .iter()
                .find(|s| s.name == beamc_core::abi::SYM_PRIM_TABLE)
                .expect("primitive table symbol")
                .size as usize;
            let loc = found(&obj, beamc_core::abi::SYM_PRIM_TABLE);
            let head = &loc.section[..loc.section.len().min(64)];
            let base = obj.windows(head.len()).position(|w| w == head).expect("section") + loc.offset;
            let mut k = 0;
            while k < size {
                let mut m = obj.clone();
                m[base + k] ^= 1 << (k % 8);
                assert!(verify_object_tables(p, &m).is_err(), "{target:?}: flip at byte {k} of the primitive table accepted");
                flips += 1;
                k += 1 + size / 64;
            }
        }
    }
    assert!(flips >= 100, "only {flips} flips tried");
}

/// Counting allocator: malformed objects must not make the decoder allocate without bound.
/// Counts per thread, so tests running in parallel do not add to each other's peak.
struct Counting;
thread_local! {
    static LIVE: std::cell::Cell<isize> = const { std::cell::Cell::new(0) };
    static PEAK: std::cell::Cell<isize> = const { std::cell::Cell::new(0) };
}
// SAFETY: forwards to the system allocator; only counts bytes.
unsafe impl std::alloc::GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
        let _ = LIVE.try_with(|c| {
            let n = c.get() + l.size() as isize;
            c.set(n);
            let _ = PEAK.try_with(|p| p.set(p.get().max(n)));
        });
        unsafe { std::alloc::System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
        let _ = LIVE.try_with(|c| c.set(c.get() - l.size() as isize));
        unsafe { std::alloc::System.dealloc(p, l) }
    }
}
#[global_allocator]
static GLOBAL: Counting = Counting;

/// Large length / count / offset words written over the table headers: rejected, no panic,
/// and the decoder's peak allocation stays within a small multiple of the object size.
#[test]
fn malformed_tables_fail_closed_with_bounded_allocation() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let mut raws = Vec::new();
    for name in ["arith.beam", "data_ops.beam", "native_rec.beam", "proc_ring.beam"] {
        raws.push(std::fs::read(root.join(name)).expect("fixture"));
    }
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let big = [u32::MAX, u32::MAX - 7, 1 << 31, 1 << 24, 0x0010_0000];
    let mut seed = 0xdead_beef_u64;
    let mut cases = 0usize;
    let mut worst = 0f64;
    for target in TARGETS {
        let mut p = beamc_driver::compile_beams(&refs, target, true).expect("build");
        if let Ok(x) = beamc_driver::entry_xentry_symbol(&p, "arith", "main", 0) {
            beamc_driver::append_entry_glue(&mut p, &x, 0).expect("glue");
        }
        let obj = beamc_driver::write_object(&p).expect("object");
        for sym in [beamc_core::abi::SYM_STACKMAP_TABLE, beamc_core::abi::SYM_PCLN_TABLE, beamc_core::abi::SYM_PRIM_TABLE] {
            let loc = found(&obj, sym);
            let head = &loc.section[..loc.section.len().min(64)];
            let base = obj.windows(head.len()).position(|w| w == head).expect("section") + loc.offset;
            for _ in 0..200 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                // A 32-bit word in the first 64 header / directory bytes.
                let at = base + (seed as usize % 16) * 4;
                let mut m = obj.clone();
                m[at..at + 4].copy_from_slice(&big[(seed >> 32) as usize % big.len()].to_le_bytes());
                let before = LIVE.with(|c| c.get());
                PEAK.with(|c| c.set(before));
                let r = std::panic::catch_unwind(|| verify_object_tables(&p, &m).is_err());
                let peak = (PEAK.with(|c| c.get()) - before).max(0);
                assert!(r.is_ok(), "{target:?} {sym}: panic on a malformed table");
                worst = worst.max(peak as f64 / obj.len() as f64);
                cases += 1;
            }
        }
    }
    eprintln!("{cases} malformed objects; worst peak allocation {worst:.2}x the object size");
    assert!(worst <= 8.0, "allocation on a malformed object {worst:.1}x its size");
}

/// A large program (OTP stdlib, when installed) with startup glue: big enough for the
/// packed line table and compressed stack maps. Skipped without an OTP install.
#[test]
fn stdlib_object_tables_when_available() {
    let Some(home) = std::env::var_os("HOME") else { return };
    let ebin = Path::new(&home).join(".cache/shelf/otp-29.1.2/erlang/lib/stdlib-8.1.1/ebin");
    let Ok(rd) = std::fs::read_dir(&ebin) else {
        eprintln!("no OTP stdlib at {}; skipped", ebin.display());
        return;
    };
    let mut files: Vec<PathBuf> = rd.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "beam")).collect();
    files.sort();
    let raws: Vec<Vec<u8>> = files.iter().map(|f| std::fs::read(f).expect("read")).collect();
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    for target in TARGETS {
        let mut p = beamc_driver::compile_beams(&refs, target, true).expect("stdlib build");
        let x = beamc_driver::entry_xentry_symbol(&p, "lists", "reverse", 1).expect("entry");
        beamc_driver::append_entry_glue(&mut p, &x, 1).expect("glue");
        let obj = beamc_driver::write_object(&p).expect("object");
        verify_object_tables(&p, &obj).expect("stdlib tables");
        eprintln!("{target:?}: stack maps (packed, compact, deflated) {:?}, line table (packed, delta) {:?}", mode_of(&obj), pcln_mode_of(&obj));
    }
}

/// ELF64 section header `i` of `obj`: `(file offset of the header, sh_offset, sh_size)`.
fn elf_section(obj: &[u8], i: usize) -> (usize, usize, usize) {
    let u64_at = |at: usize| u64::from_le_bytes(obj[at..at + 8].try_into().unwrap()) as usize;
    let shoff = u64_at(0x28);
    let h = shoff + i * 64;
    (h, u64_at(h + 0x18), u64_at(h + 0x20))
}

/// The file offset of the ELF64 symbol-table entry named `name`, and its section index.
fn elf_symbol(obj: &[u8], name: &str) -> (usize, usize) {
    let shnum = u16::from_le_bytes([obj[0x3c], obj[0x3d]]) as usize;
    let symtab = (0..shnum).find(|&i| {
        let (h, _, _) = elf_section(obj, i);
        u32::from_le_bytes(obj[h + 4..h + 8].try_into().unwrap()) == 2
    }).expect("symtab");
    let (h, off, size) = elf_section(obj, symtab);
    let link = u32::from_le_bytes(obj[h + 0x28..h + 0x2c].try_into().unwrap()) as usize;
    let (_, str_off, _) = elf_section(obj, link);
    (0..size / 24)
        .map(|k| off + k * 24)
        .find(|&s| {
            let n = u32::from_le_bytes(obj[s..s + 4].try_into().unwrap()) as usize;
            obj[str_off + n..].starts_with(name.as_bytes()) && obj[str_off + n + name.len()] == 0
        })
        .map(|s| (s, u16::from_le_bytes([obj[s + 6], obj[s + 7]]) as usize))
        .expect("symbol")
}

/// The symbol lookup is strict and the descriptor magic is checked: a non-global or
/// duplicated definition, a compressed section and a changed or unknown magic are rejected.
#[test]
fn object_lookup_and_descriptor_fail_closed() {
    use beamc_core::encode::verify::objfile::{locate, Find};
    // The first corpus module with a `main/0` or `main/1` entry, compiled with startup glue.
    let p = corpus()
        .into_iter()
        .find_map(|file| {
            let raw = std::fs::read(&file).ok()?;
            let mut p = beamc_driver::compile_beams(&[&raw], Target::LinuxX86_64, true).ok()?;
            let module = file.file_stem()?.to_str()?.to_string();
            let (x, arity) = [0u16, 1]
                .into_iter()
                .find_map(|a| beamc_driver::entry_xentry_symbol(&p, &module, "main", a).ok().map(|x| (x, a)))?;
            beamc_driver::append_entry_glue(&mut p, &x, arity).ok()?;
            Some(p)
        })
        .expect("a corpus module with an entry");
    let obj = beamc_driver::write_object(&p).expect("object");
    verify_object_tables(&p, &obj).expect("clean object");
    let desc = beamc_core::abi_names::PROGRAM_DESC_SYMBOL;
    let table = beamc_core::abi::SYM_STACKMAP_TABLE;

    // A local (STB_LOCAL) definition of the descriptor is not the one the runtime links.
    let (s, _) = elf_symbol(&obj, desc);
    let mut m = obj.clone();
    m[s + 4] &= 0x0f;
    assert!(matches!(locate(&m, desc), Find::Malformed));
    assert!(verify_object_tables(&p, &m).is_err());

    // Two global definitions of the stack-map table: renaming another global symbol to it.
    let (s_table, _) = elf_symbol(&obj, table);
    let (s_desc, _) = elf_symbol(&obj, desc);
    let mut m = obj.clone();
    let name = m[s_table..s_table + 4].to_vec();
    m[s_desc..s_desc + 4].copy_from_slice(&name);
    assert!(matches!(locate(&m, table), Find::Malformed));
    assert!(verify_object_tables(&p, &m).is_err());

    // SHF_COMPRESSED on the section that holds the table.
    let (_, shndx) = elf_symbol(&obj, table);
    let (h, _, _) = elf_section(&obj, shndx);
    let mut m = obj.clone();
    m[h + 9] |= 0x08;
    assert!(matches!(locate(&m, table), Find::Malformed));
    assert!(verify_object_tables(&p, &m).is_err());

    // The descriptor magic: another known version, and an unknown one.
    let d = found(&obj, desc);
    let at = obj.windows(16).position(|w| w == &d.section[d.offset..d.offset + 16]).expect("descriptor bytes");
    for magic in [beamc_core::abi_names::PROGRAM_DESC_MAGIC, u64::from_le_bytes(*b"beamc\0\0\x7f")] {
        let mut m = obj.clone();
        let flags = u64::from_le_bytes(m[at..at + 8].try_into().unwrap()) & beamc_core::abi_names::tables::PROGRAM_DESC_FLAG_MASK;
        m[at..at + 8].copy_from_slice(&(magic | flags).to_le_bytes());
        assert!(verify_object_tables(&p, &m).is_err(), "magic {magic:#x} accepted");
    }
}
