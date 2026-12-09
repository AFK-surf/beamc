//! `lower_rt::verify_lower_rt`: the production safepoints of real modules are accepted, and
//! mutated safepoint tables / liveness certificates are rejected (mutation testing).
//!
//! * `stackmap_checker_kills_mutants_on_fixtures` runs on the bundled fixtures.
//! * `stackmap_checker_mutants_corpus` (`--ignored`) runs on every `.beam` below the
//!   directories of `BEAMC_MUTATION_DIRS=dir1:dir2` (default: the repository's own fixtures)
//!   and prints the module / function / mutant counts.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use beamc_core::abi::GcRootKind;
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::lower_rt::{
    self, bs_webs_lv, compute_liveness, gc_root_kind, verify_lower_rt, BsWebs, Liveness,
    LowFunction, Safepoint,
};
use beamc_core::ssa::ValId;
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

/// Mutants generated per class and function at most (deterministic stride sampling).
const PER_CLASS: usize = 64;

#[derive(Default, Debug)]
struct Stats {
    modules: usize,
    modules_skipped: usize,
    functions: usize,
    safepoints: usize,
    roots: usize,
    mutants: usize,
    missed: usize,
    /// Certificate additions the checker accepted (sound over-approximations, informational).
    cert_add_accepted: usize,
    cert_add: usize,
    verify_time: Duration,
    missed_examples: Vec<String>,
}

fn sample(n: usize) -> impl Iterator<Item = usize> {
    let step = n.div_ceil(PER_CLASS).max(1);
    (0..n).step_by(step)
}

fn check(
    st: &mut Stats,
    low: &LowFunction,
    webs: &BsWebs,
    lv: &Liveness,
    sps: &[Safepoint],
    what: &str,
) {
    st.mutants += 1;
    if verify_lower_rt(&low.ssa, lv, webs, sps).is_ok() {
        st.missed += 1;
        if st.missed_examples.len() < 20 {
            st.missed_examples.push(format!(
                "fn {} ({}/{}): {what}",
                low.ssa.id.0, low.ssa.mod_atom, low.ssa.fun_atom
            ));
        }
    }
}

fn mutate_function(st: &mut Stats, low: &LowFunction) {
    let f = &low.ssa;
    let lv = compute_liveness(f);
    let webs = bs_webs_lv(f, &lv);
    let t0 = Instant::now();
    let ok = verify_lower_rt(f, &lv, &webs, &low.safepoints);
    st.verify_time += t0.elapsed();
    ok.unwrap_or_else(|e| panic!("production safepoints rejected: {}", e.message));
    st.functions += 1;
    st.safepoints += low.safepoints.len();
    let sps = &low.safepoints;
    let n = sps.len();
    st.roots += sps.iter().map(|s| s.roots.len()).sum::<usize>();
    let root_slots: Vec<(usize, usize)> = sps
        .iter()
        .enumerate()
        .flat_map(|(i, s)| (0..s.roots.len()).map(move |j| (i, j)))
        .collect();
    // Delete an entry.
    for i in sample(n) {
        let mut m = sps.clone();
        m.remove(i);
        check(st, low, &webs, &lv, &m, &format!("delete entry {i}"));
    }
    // Duplicate an entry.
    for i in sample(n) {
        let mut m = sps.clone();
        m.insert(i, sps[i].clone());
        check(st, low, &webs, &lv, &m, &format!("duplicate entry {i}"));
    }
    // Move an entry (instruction / block / line).
    for i in sample(n) {
        let mut m = sps.clone();
        m[i].instr += 1;
        check(st, low, &webs, &lv, &m, &format!("instr+1 entry {i}"));
        if m[i].instr > 1 {
            let mut m = sps.clone();
            m[i].instr -= 1;
            check(st, low, &webs, &lv, &m, &format!("instr-1 entry {i}"));
        }
        let mut m = sps.clone();
        m[i].block += 1;
        check(st, low, &webs, &lv, &m, &format!("block+1 entry {i}"));
        let mut m = sps.clone();
        m[i].line ^= 1;
        check(st, low, &webs, &lv, &m, &format!("line entry {i}"));
    }
    // Swap two adjacent entries with different positions.
    for i in sample(n.saturating_sub(1)) {
        if (sps[i].block, sps[i].instr) != (sps[i + 1].block, sps[i + 1].instr) {
            let mut m = sps.clone();
            m.swap(i, i + 1);
            check(st, low, &webs, &lv, &m, &format!("swap entries {i}"));
        }
    }
    // Delete a root / change its kind.
    for k in sample(root_slots.len()) {
        let (i, j) = root_slots[k];
        let mut m = sps.clone();
        m[i].roots.remove(j);
        check(
            st,
            low,
            &webs,
            &lv,
            &m,
            &format!("delete root {j} of entry {i}"),
        );
        for kind in [
            GcRootKind::TaggedTerm,
            GcRootKind::RawHeapPtr,
            GcRootKind::BinaryMatchBase,
        ] {
            if kind != sps[i].roots[j].1 {
                let mut m = sps.clone();
                m[i].roots[j].1 = kind;
                check(
                    st,
                    low,
                    &webs,
                    &lv,
                    &m,
                    &format!("kind {kind:?} root {j} of entry {i}"),
                );
            }
        }
    }
    // Reorder / duplicate roots.
    for i in sample(n) {
        if sps[i].roots.len() >= 2 {
            let mut m = sps.clone();
            m[i].roots.swap(0, 1);
            check(
                st,
                low,
                &webs,
                &lv,
                &m,
                &format!("unsorted roots of entry {i}"),
            );
        }
        if !sps[i].roots.is_empty() {
            let mut m = sps.clone();
            let r = m[i].roots[0];
            m[i].roots.insert(0, r);
            check(
                st,
                low,
                &webs,
                &lv,
                &m,
                &format!("duplicate root of entry {i}"),
            );
        }
    }
    // Add a GC-typed value that is not a root (a dead or not-yet-defined value).
    for i in sample(n) {
        let have: Vec<ValId> = sps[i].roots.iter().map(|r| r.0).collect();
        let cand = (0..f.val_types.len() as u32)
            .map(ValId)
            .find(|v| !have.contains(v) && gc_root_kind(f.val_types[v.0 as usize]).is_some());
        if let Some(v) = cand {
            let kind = gc_root_kind(f.val_types[v.0 as usize]).unwrap();
            let mut m = sps.clone();
            let at = m[i].roots.partition_point(|r| r.0 .0 < v.0);
            m[i].roots.insert(at, (v, kind));
            check(
                st,
                low,
                &webs,
                &lv,
                &m,
                &format!("extra root v{} in entry {i}", v.0),
            );
        }
        // Add a scalar value as a root.
        let scalar = (0..f.val_types.len() as u32)
            .map(ValId)
            .find(|v| gc_root_kind(f.val_types[v.0 as usize]).is_none());
        if let Some(v) = scalar {
            let mut m = sps.clone();
            let at = m[i].roots.partition_point(|r| r.0 .0 < v.0);
            m[i].roots.insert(at, (v, GcRootKind::TaggedTerm));
            check(
                st,
                low,
                &webs,
                &lv,
                &m,
                &format!("scalar root v{} in entry {i}", v.0),
            );
        }
    }
    // Liveness certificate: dropping any live-in value must be caught (the producer's sets
    // are the least fixpoint).
    let pairs: Vec<(usize, usize)> = (0..f.blocks.len())
        .flat_map(|b| (lv.start[b] as usize..lv.start[b + 1] as usize).map(move |i| (b, i)))
        .collect();
    for k in sample(pairs.len()) {
        let (b, i) = pairs[k];
        let mut c = lv.clone();
        c.vals.remove(i);
        for s in &mut c.start[b + 1..] {
            *s -= 1;
        }
        check(
            st,
            low,
            &webs,
            &c,
            sps,
            &format!("cert drop v{} from block {b}", lv.vals[i].0),
        );
    }
    // Liveness certificate: adding a value may be a sound over-approximation (informational).
    for b in sample(f.blocks.len()) {
        let li = lv.live_in(b);
        let cand = (0..f.val_types.len() as u32)
            .map(ValId)
            .find(|v| !li.contains(v));
        if let Some(v) = cand {
            let mut c = lv.clone();
            let at = lv.start[b] as usize + li.partition_point(|x| x.0 < v.0);
            c.vals.insert(at, v);
            for s in &mut c.start[b + 1..] {
                *s += 1;
            }
            st.cert_add += 1;
            if verify_lower_rt(f, &c, &webs, sps).is_ok() {
                st.cert_add_accepted += 1;
            }
        }
    }
    // Malformed certificate shapes.
    if !lv.vals.is_empty() {
        let mut c = lv.clone();
        c.vals.push(ValId(0));
        check(st, low, &webs, &c, sps, "cert trailing value");
    }
    if f.blocks.len() >= 2 {
        let mut c = lv.clone();
        c.start[1] = lv.vals.len() as u32 + 10;
        check(st, low, &webs, &c, sps, "cert non-monotone offsets");
    }
    let mut c = lv.clone();
    c.start.push(lv.vals.len() as u32);
    check(st, low, &webs, &c, sps, "cert extra block");
}

fn run_module(st: &mut Stats, raw: &[u8]) {
    let Ok(module) = decode_module(raw) else {
        st.modules_skipped += 1;
        return;
    };
    let beam = BeamProgram {
        modules: vec![module],
    };
    let Ok(ssa) = beamc_core::ssa::lift_program(&beam) else {
        st.modules_skipped += 1;
        return;
    };
    let Ok(opt) = beamc_core::opt::optimize_program(&ssa, &ProgramWitness::default()) else {
        st.modules_skipped += 1;
        return;
    };
    let low = lower_rt::lower_program(&opt, Target::LinuxX86_64)
        .unwrap_or_else(|e| panic!("lower_rt rejected a module: [{}] {}", e.stage, e.message));
    st.modules += 1;
    for f in &low.functions {
        mutate_function(st, f);
    }
}

fn beams_below(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n == "target" || n == ".git") {
                continue;
            }
            beams_below(&p, out);
        } else if p.extension().is_some_and(|e| e == "beam") {
            out.push(p);
        }
    }
}

fn run_dirs(dirs: &[PathBuf]) -> Stats {
    let mut files = Vec::new();
    for d in dirs {
        beams_below(d, &mut files);
    }
    let mut st = Stats::default();
    for p in &files {
        run_module(&mut st, &std::fs::read(p).unwrap());
    }
    st
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn report(st: &Stats) {
    eprintln!(
        "modules {} (skipped before lower_rt: {}), functions {}, safepoints {}, roots {}, \
         mutants {}, missed {}, certificate additions accepted {}/{}, verify time {:?}",
        st.modules,
        st.modules_skipped,
        st.functions,
        st.safepoints,
        st.roots,
        st.mutants,
        st.missed,
        st.cert_add_accepted,
        st.cert_add,
        st.verify_time
    );
    for m in &st.missed_examples {
        eprintln!("  missed: {m}");
    }
}

#[test]
fn stackmap_checker_kills_mutants_on_fixtures() {
    let root = repo_root();
    let st = run_dirs(&[
        root.join("tests/fixtures"),
        root.join("crates/beamc-driver/tests/clbg_fixtures"),
    ]);
    report(&st);
    assert!(
        st.modules >= 4 && st.functions > 0 && st.mutants > 1000,
        "{st:?}"
    );
    assert_eq!(st.missed, 0, "{:?}", st.missed_examples);
}

#[test]
#[ignore]
fn stackmap_checker_mutants_corpus() {
    let dirs: Vec<PathBuf> = match std::env::var("BEAMC_MUTATION_DIRS") {
        Ok(v) => v
            .split(':')
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .collect(),
        Err(_) => vec![repo_root()],
    };
    let st = run_dirs(&dirs);
    report(&st);
    assert_eq!(st.missed, 0, "{:?}", st.missed_examples);
}
