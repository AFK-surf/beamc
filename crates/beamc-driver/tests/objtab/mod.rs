//! `verify_object_tables` (V1.7d) helpers shared by `object_tables_tests` and
//! `verify_switch_tests`: the repository-corpus gate runs inside `verify_switch_tests` on the
//! builds it already makes (each module compiled once per target), the mutation and stdlib
//! tests stay in `object_tables_tests`.

#![allow(dead_code)]

use beamc_core::encode::verify::objtab::verify_object_tables;
use beamc_core::encode::CompiledProgram;
use beamc_core::Target;
use std::path::{Path, PathBuf};

/// The repository fixtures the object-table gate covers: `tests/fixtures` and
/// `crates/beamc-driver/tests`, one per module name (sorted by path).
pub fn corpus() -> Vec<PathBuf> {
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
pub fn found(obj: &[u8], name: &str) -> beamc_core::encode::verify::objfile::Located {
    match beamc_core::encode::verify::objfile::locate(obj, name) {
        beamc_core::encode::verify::objfile::Find::Found(l) => l,
        _ => panic!("{name}: no unique global definition"),
    }
}

/// `(packed, compact, deflated)` of the stack-map table written in `obj`.
pub fn mode_of(obj: &[u8]) -> (bool, bool, bool) {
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
pub fn pcln_mode_of(obj: &[u8]) -> (bool, bool) {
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

/// A glued object's stack-map `(packed, compact, deflated)` and line-table `(packed, delta)`
/// forms.
pub type Forms = ((bool, bool, bool), (bool, bool));

/// What the object-table gate found for one module built for one target.
#[derive(Default)]
pub struct Outcome {
    /// The plain object's tables verified.
    pub checked: bool,
    /// With startup glue (`main/0`, else `main/1`): the glued object's tables verified, with
    /// their forms.
    pub glued: Option<Forms>,
    pub failures: Vec<String>,
}

/// The written tables of `obj` (the object of `p`, compiled from `file` for `target`) are the
/// validated ones, and so are those of the object with startup glue (an executable's object:
/// versioned descriptor, packed tables).
pub fn check(file: &Path, target: Target, p: &CompiledProgram, obj: &[u8]) -> Outcome {
    let mut out = Outcome::default();
    match verify_object_tables(p, obj) {
        Ok(()) => out.checked = true,
        Err(e) => out.failures.push(format!("{target:?} {}: {}", file.display(), e.message)),
    }
    let module = file.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
    for arity in [0u16, 1] {
        let Ok(x) = beamc_driver::entry_xentry_symbol(p, module, "main", arity) else { continue };
        let mut g = p.clone();
        if beamc_driver::append_entry_glue(&mut g, &x, arity).is_err() {
            continue;
        }
        let obj = beamc_driver::write_object(&g).expect("object");
        match verify_object_tables(&g, &obj) {
            Ok(()) => out.glued = Some((mode_of(&obj), pcln_mode_of(&obj))),
            Err(e) => out.failures.push(format!("{target:?} {} (glued): {}", file.display(), e.message)),
        }
        break;
    }
    out
}

/// The per-target totals over the corpus: at least 100 plain and 10 glued objects checked, a
/// packed stack-map table among the glued ones, no failure.
pub fn gate(target: Target, outcomes: &[&Outcome]) {
    let mut checked = 0usize;
    let mut glued = 0usize;
    let mut modes = std::collections::BTreeMap::new();
    let mut pcln_modes = std::collections::BTreeMap::new();
    let mut failures = Vec::new();
    for o in outcomes {
        checked += usize::from(o.checked);
        if let Some((m, l)) = o.glued {
            glued += 1;
            *modes.entry(m).or_insert(0usize) += 1;
            *pcln_modes.entry(l).or_insert(0usize) += 1;
        }
        failures.extend(o.failures.iter().cloned());
    }
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
    assert!(checked >= 100, "{target:?}: too few objects checked: {checked}");
    assert!(glued >= 10, "{target:?}: too few glued objects checked: {glued}");
    eprintln!("{target:?}: checked {checked} plain and {glued} glued objects; glued table forms (packed, compact, deflated): {modes:?}; line tables (packed, delta): {pcln_modes:?}");
    assert!(modes.keys().any(|m| m.0), "{target:?}: no packed stack-map table exercised");
}
