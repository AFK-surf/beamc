//! Route B v0 (`beamc_core::opt_verify`): every `schedule` / `remat` output the corpus
//! produces validates against its input, and corrupted outputs are rejected.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt;
use beamc_core::opt::rewrite::{remat_consts, schedule_coalesce_adjacent_arith};
use beamc_core::opt_verify::{validate_same_cfg, VALID};
use beamc_core::ssa::{SsaFunction, SsaInstr, SsaProgram};
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn find_beams(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            find_beams(&p, out);
        } else if p.extension().is_some_and(|x| x == "beam") {
            out.push(p);
        }
    }
}

/// Every in-repo module (first file per module name) as one program.
fn corpus() -> (BeamProgram, SsaProgram) {
    let root = repo_root();
    let mut files = Vec::new();
    find_beams(&root.join("tests/fixtures"), &mut files);
    find_beams(&root.join("crates"), &mut files);
    files.sort();
    let mut seen = std::collections::BTreeSet::new();
    let mut modules = Vec::new();
    for f in &files {
        let Ok(bytes) = std::fs::read(f) else { continue };
        let Ok(m) = decode_module(&bytes) else { continue };
        if seen.insert(m.name.clone()) {
            modules.push(m);
        }
    }
    let beam = BeamProgram { modules };
    let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
    (beam, ssa)
}

#[derive(Default, Debug)]
struct Tally {
    schedule_changed: usize,
    remat_changed: usize,
    rejected: Vec<(String, u32, u8)>,
}

impl Tally {
    fn merge(&mut self, o: Tally) {
        self.schedule_changed += o.schedule_changed;
        self.remat_changed += o.remat_changed;
        self.rejected.extend(o.rejected);
    }
}

fn check_program(p: &SsaProgram, stage: &str) -> Tally {
    let n = p.functions.len();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| {
        std::cmp::Reverse(p.functions[i].blocks.iter().map(|b| b.instrs.len() + 1).sum::<usize>())
    });
    let threads = std::thread::available_parallelism().map_or(1, |k| k.get()).min(8);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let parts: Vec<Tally> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut t = Tally::default();
                    while let Some(&i) = order.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        let f = &p.functions[i];
                        let mut g = f.clone();
                        if schedule_coalesce_adjacent_arith(&mut g) > 0 {
                            t.schedule_changed += 1;
                            let c = validate_same_cfg(f, &g);
                            if c != VALID {
                                t.rejected.push((format!("{stage}/schedule"), f.id.0, c));
                            }
                        }
                        let mut h = f.clone();
                        if remat_consts(&mut h) > 0 {
                            t.remat_changed += 1;
                            let c = validate_same_cfg(f, &h);
                            if c != VALID {
                                t.rejected.push((format!("{stage}/remat"), f.id.0, c));
                            }
                        }
                    }
                    t
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    let mut out = Tally::default();
    for part in parts {
        out.merge(part);
    }
    out.rejected.sort_by_key(|(_, id, _)| *id);
    out
}

#[test]
fn corpus_schedule_and_remat_outputs_validate() {
    let (beam, ssa) = corpus();
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let (t_staged, (st, t_final)) = std::thread::scope(|s| {
        let staged = s.spawn(|| {
            let mut t = check_program(&ssa, "lift");
            let mut run = opt::opt_begin(&ssa, &w).unwrap();
            opt::opt_fold(&mut run);
            t.merge(check_program(&run.p, "fold"));
            opt::opt_inline_tco(&mut run);
            t.merge(check_program(&run.p, "inline_tco"));
            opt::opt_sroa_dualabi(&mut run, &w);
            t.merge(check_program(&run.p, "sroa_dualabi"));
            t
        });
        let (out, st) = opt::optimize_program_with_verify(&ssa, &w, true).unwrap();
        assert!(!st.fell_back);
        // The production wrappers (`schedule_validated`, `remat_validated`) ran on every changed
        // output of the default chain: the corpus gate is 0 rejected.
        assert!(st.opt_verify_validated > 0, "the wrappers must validate something: {st:?}");
        assert_eq!(st.opt_verify_rejected, 0, "production rejections: {st:?}");
        let tf = check_program(&out, "final");
        let ts = staged.join().unwrap_or_else(|e| std::panic::resume_unwind(e));
        (ts, (st, tf))
    });
    let mut t = t_staged;
    t.merge(t_final);
    eprintln!(
        "opt_verify v0: schedule changed {} functions, remat changed {} functions, {} rejected; production: {} validated, {} rejected",
        t.schedule_changed,
        t.remat_changed,
        t.rejected.len(),
        st.opt_verify_validated,
        st.opt_verify_rejected
    );
    assert!(t.schedule_changed + t.remat_changed > 0, "the corpus must exercise the passes");
    assert!(t.rejected.is_empty(), "rejected: {:?}", &t.rejected[..t.rejected.len().min(20)]);
}

/// Unchanged functions validate; corrupting a changed output in a way the passes never do is
/// rejected.
#[test]
fn corrupted_outputs_are_rejected() {
    let (_, ssa) = corpus();
    let mut checked = 0;
    for f in &ssa.functions {
        assert_eq!(validate_same_cfg(f, f), VALID, "identity must validate");
        // Swap a constant's value: the defined value's symbol changes.
        let mut g: SsaFunction = f.clone();
        let mut hit = false;
        for b in &mut g.blocks {
            for ins in &mut b.instrs {
                if !hit {
                    if let SsaInstr::ConstSmall { val, .. } = ins {
                        *val = val.wrapping_add(1);
                        hit = true;
                    }
                }
            }
        }
        if hit {
            assert_ne!(validate_same_cfg(f, &g), VALID, "changed constant must be rejected");
            checked += 1;
        }
        // Drop a barrier (the first non-floating instruction of a block with ≥ 2 such).
        let mut h: SsaFunction = f.clone();
        let mut dropped = false;
        for b in &mut h.blocks {
            if !dropped {
                if let Some(k) = b.instrs.iter().position(|i| matches!(i, SsaInstr::RedsCheck { .. })) {
                    b.instrs.remove(k);
                    dropped = true;
                }
            }
        }
        if dropped {
            assert_ne!(validate_same_cfg(f, &h), VALID, "dropped barrier must be rejected");
        }
    }
    assert!(checked > 10);
}

/// Two overflow-checked additions with *different* exits must not be reordered: when both
/// overflow, `f` leaves through the first one's exit and the swapped `g` through the other's.
/// Two with the *same* exit may be (whichever fails, control goes to that block).
#[test]
fn reordering_checked_rows_with_different_exits_is_rejected() {
    use beamc_core::ssa::{BlockId, CallConv, FuncId, SsaBlock, SsaTerm, ValId, ValType};
    let add = |dst: u32, l: u32, r: u32, exit: u32| SsaInstr::Add {
        dst: ValId(dst),
        lhs: ValId(l),
        rhs: ValId(r),
        overflow: Some(BlockId(exit)),
    };
    let ret = |a: u32, b: u32| SsaTerm::Return(vec![ValId(a), ValId(b)]);
    let make = |first: SsaInstr, second: SsaInstr, nblocks: usize| SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity: 4,
        conv: CallConv::UnboxedWorker,
        param_types: vec![ValType::I64; 4],
        ret_types: vec![ValType::I64; 2],
        blocks: vec![
            SsaBlock {
                id: BlockId(0),
                params: (0..4).map(ValId).collect(),
                instrs: vec![first, second],
                term: ret(4, 5),
            },
            SsaBlock { id: BlockId(1), params: vec![], instrs: vec![], term: ret(0, 1) },
            SsaBlock { id: BlockId(2), params: vec![], instrs: vec![], term: ret(2, 3) },
        ][..nblocks]
            .to_vec(),
        val_types: vec![ValType::I64; 6],
    };
    let f = make(add(4, 0, 1, 1), add(5, 2, 3, 2), 3);
    assert_eq!(validate_same_cfg(&f, &f), VALID, "identity");
    let g = make(add(5, 2, 3, 2), add(4, 0, 1, 1), 3);
    assert_ne!(validate_same_cfg(&f, &g), VALID, "different exits reordered");
    let f1 = make(add(4, 0, 1, 1), add(5, 2, 3, 1), 2);
    let g1 = make(add(5, 2, 3, 1), add(4, 0, 1, 1), 2);
    assert_eq!(validate_same_cfg(&f1, &f1), VALID, "identity (same exit)");
    assert_eq!(validate_same_cfg(&f1, &g1), VALID, "same exit reordered");
}
