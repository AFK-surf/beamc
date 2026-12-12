//! Corpus gate: every dense jump-table dispatch defines its index register `s0` from the key
//! in the straight-line code before the dispatch label.
//!
//! A dense dispatch (`Label(dispatch); TailJmpInd`) is encoded as a load from `table[s0]`, so
//! the selector's copy of the key into `s0` must survive the Mach peepholes. They once took
//! `s0` for dead at the `TailJmpInd` and folded the copy into the bounds check, leaving a stale
//! index (pgo's PostgreSQL authentication decoder took the catch-all clause). This test walks
//! the production pipeline (lift, oracle, `lower_program`, `select_and_validate`) and inspects
//! the selected code directly; it does not call the liveness checks it guards.
//!
//! The corpus is the repository's `.beam` fixtures; `SCAN_DIRS=dir[:dir...]` adds more
//! (e.g. an OTP `lib` directory).

use beamc_core::mach::{reg_info, AluOp, MachOp, ShiftOp, SwitchTableKind};
use beamc_core::Target;
use std::collections::HashSet;
use std::path::PathBuf;

fn writes(op: &MachOp, reg: u8) -> bool {
    match op {
        MachOp::MovRR { dst, .. }
        | MachOp::MovRI { dst, .. }
        | MachOp::Load { dst, .. }
        | MachOp::Lea { dst, .. }
        | MachOp::AluRR { dst, .. }
        | MachOp::AluRI { dst, .. }
        | MachOp::Shift { dst, .. }
        | MachOp::LoadIdx { dst, .. }
        | MachOp::SetCC { dst, .. }
        | MachOp::LeaSym { dst, .. }
        | MachOp::PrimDesc { dst, .. } => *dst == reg,
        _ => false,
    }
}

fn corpus() -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = std::env::var("SCAN_DIRS")
        .unwrap_or_default()
        .split(':')
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .collect();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    dirs.push(root.join("tests/fixtures"));
    dirs.push(root.join("crates/beamc-driver/tests"));
    let mut files = Vec::new();
    while let Some(dir) = dirs.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|x| x == "beam") {
                files.push(path);
            }
        }
    }
    files.sort();
    let mut seen = HashSet::new();
    files.retain(|p| seen.insert(p.file_name().map(|n| n.to_os_string())));
    files
}

#[test]
fn dense_dispatches_write_their_index() {
    let files = corpus();
    for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
        let s0 = reg_info(target).s0;
        let (mut dense, mut bad) = (0usize, Vec::new());
        for file in &files {
            let raw = std::fs::read(file).unwrap();
            let Ok(module) = beamc_core::beam::decode_module(&raw) else { continue };
            let program = beamc_core::beam::BeamProgram { modules: vec![module] };
            let Ok(ssa) = beamc_core::ssa::lift_program(&program) else { continue };
            let oracle = beamc_oracle::analyze_and_optimize_for(&program, &ssa, target);
            let Ok(low) = beamc_core::lower_rt::lower_program(&oracle.optimized_ssa, target) else {
                continue;
            };
            let Ok(mach) = beamc_core::mach::select_and_validate(&low, target, &oracle.witness.regalloc)
            else {
                continue;
            };
            for (fi, f) in mach.functions.iter().enumerate() {
                for table in &f.jump_tables {
                    if !matches!(table.kind, SwitchTableKind::Dense) {
                        continue;
                    }
                    let Some(p) = f.ops.iter().position(|op| *op == MachOp::Label(table.dispatch))
                    else {
                        continue;
                    };
                    dense += 1;
                    // Walk back over the straight-line code to the write that defines the
                    // index: `emit_table_index` copies the key into `s0` (`MovRR`; the
                    // peepholes may turn the copy into a reload or an immediate), then only
                    // subtracts the first key and shifts out the tag in place; a bounds check
                    // in between compares `s0` itself.
                    let mut k = p;
                    let mut written = false;
                    while k > 0 {
                        k -= 1;
                        let op = &f.ops[k];
                        match op {
                            MachOp::AluRI { op: AluOp::Sub, dst, .. }
                            | MachOp::Shift { op: ShiftOp::Shr, dst, .. }
                                if *dst == s0 =>
                            {
                                continue
                            }
                            MachOp::MovRR { dst, src } if *dst == s0 && *src != s0 => {
                                written = true;
                                break;
                            }
                            MachOp::Load { dst, .. } | MachOp::MovRI { dst, .. } if *dst == s0 => {
                                written = true;
                                break;
                            }
                            // The bounds check between the copy and the dispatch tests the index.
                            MachOp::CmpRI { a, .. } | MachOp::CmpRR { a, .. } if *a != s0 => break,
                            _ => {}
                        }
                        if writes(op, s0)
                            || matches!(
                                op,
                                MachOp::Label(_)
                                    | MachOp::Jmp { .. }
                                    | MachOp::Ret
                                    | MachOp::TailJmpInd { .. }
                                    | MachOp::TailJmpFunc { .. }
                            )
                        {
                            break;
                        }
                    }
                    if !written {
                        let window = &f.ops[p.saturating_sub(4)..(p + 2).min(f.ops.len())];
                        bad.push(format!("{} fn {fi}: {window:?}", file.display()));
                    }
                }
            }
        }
        eprintln!("{target:?}: {dense} dense dispatches, {} without an index write", bad.len());
        assert!(dense > 0, "{target:?}: the corpus has no dense dispatch");
        assert!(bad.is_empty(), "{target:?}: dense dispatches read a stale s0:\n{}", bad.join("\n"));
    }
}
