//! Route B cut-point validator, symbolic part (`opt_verify::sim`, R2) on the repo corpus.
//!
//! For every function of every tracked `.beam` (lifted, and after the optimizer):
//! * the identity certificate of `f` against itself is accepted;
//! * CFG-preserving per-function passes (`dce`, `remat_consts`, `schedule_coalesce_adjacent_arith`)
//!   are validated with the identity certificate; acceptance is reported per pass and reject code
//!   (any rejection is incompleteness, not unsoundness, and is listed);
//! * mutations that change behaviour (a constant changed, `Branch` arms swapped, a call
//!   dropped, a returned value replaced) are rejected.
//!
//! The same walk (one load of each module, one run of each pass) also checks the small checker
//! (`certcheck`, SSA → SSA side) against the certificates the engine emits (`emit`):
//! * every identity certificate `sim` accepts, and every CFG-preserving pass output it accepts,
//!   is accepted by the checker with the certificate built from `sim`'s trace (completeness
//!   of the checker against the engine on these inputs);
//! * behaviour-changing mutants checked with the unmutated run's certificate are rejected.
//!
//! The same walk also runs, on the same load and optimizer run of each module (formerly each
//! its own corpus walk: `opt_cut_structure`, `wf_prim_rules`, `same_block_corpus`):
//! * `cut_structure`: for every function, the identity certificate is structurally valid and
//!   each of a fixed set of corruptions of it is rejected with the expected code;
//! * `wf_stages`: every stage boundary of the optimizer passes `wf::check_program` (the
//!   optimizer run is that staged run, the same program `optimize_program_with_stats` gives);
//! * `same_block`: `opt_verify::shape::same_block` is the derived `==` on every block pair of
//!   each lifted function and its optimized version, and on single-field mutants.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::certfmt::{self, Cert};
use beamc_core::certcheck;
use beamc_core::opt::{self, rewrite};
use beamc_core::opt_verify::cut::{self, CutCert, REJECT_RANK};
use beamc_core::opt_verify::{emit, sim, VALID};
use beamc_core::ssa::{lift_program, PrimOp, SsaFunction, SsaInstr, SsaTerm, ValType};
use std::collections::BTreeMap;
use std::path::Path;

mod cut_structure;
mod same_block;
mod wf_stages;

/// Lifted and optimized functions of one module (`None`: it does not decode or lift). The
/// optimizer runs as `wf_stages::run` (counted in `wf`); its `Err` gives no optimized functions.
fn load(p: &Path, wf: &mut wf_stages::Count) -> Option<(Vec<SsaFunction>, Vec<SsaFunction>)> {
    let bytes = std::fs::read(p).ok()?;
    let beam = BeamProgram { modules: vec![decode_module(&bytes).ok()?] };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let out = wf_stages::run(wf, &ssa, &w).map(|p| p.functions).unwrap_or_default();
    Some((ssa.functions, out))
}

fn check(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    let s = cut::check_structure(f, g, c);
    if s != VALID {
        return s;
    }
    sim::check_paths(f, g, c)
}

#[derive(Default)]
struct Count {
    funcs: u64,
    /// (what, code) -> count
    codes: BTreeMap<(String, u8), u64>,
    mutants: u64,
    misses: Vec<String>,
    notes: Vec<String>,
}

fn tally(c: &mut Count, what: &str, code: u8) {
    *c.codes.entry((what.to_string(), code)).or_default() += 1;
}

fn mutant(c: &mut Count, what: &str, f: &SsaFunction, g: &SsaFunction) {
    mutant_with(c, what, f, g, &cut::identity_cert(f));
}

fn mutant_with(c: &mut Count, what: &str, f: &SsaFunction, g: &SsaFunction, cert: &CutCert) {
    c.mutants += 1;
    let r = check(f, g, cert);
    tally(c, &format!("mutant {what}"), r);
    if r == VALID && c.misses.len() < 30 {
        c.misses.push(format!("{what}: f{} accepted", f.id.0));
    }
}

fn first_const_small(f: &SsaFunction) -> Option<(usize, usize)> {
    for (b, blk) in f.blocks.iter().enumerate() {
        for (k, ins) in blk.instrs.iter().enumerate() {
            if let SsaInstr::ConstSmall { dst, .. } = ins {
                if f.val_types[dst.0 as usize] == ValType::Term {
                    return Some((b, k));
                }
            }
        }
    }
    None
}

/// The overflow target of an overflow-checked `Add` / `Sub` / `Mul`.
fn overflow_of(i: &SsaInstr) -> Option<beamc_core::ssa::BlockId> {
    match i {
        SsaInstr::Add { overflow, .. } | SsaInstr::Sub { overflow, .. } | SsaInstr::Mul { overflow, .. } => *overflow,
        _ => None,
    }
}

fn set_overflow(i: &mut SsaInstr, t: beamc_core::ssa::BlockId) {
    match i {
        SsaInstr::Add { overflow, .. } | SsaInstr::Sub { overflow, .. } | SsaInstr::Mul { overflow, .. } => *overflow = Some(t),
        _ => unreachable!(),
    }
}

fn arith_dst(i: &SsaInstr) -> beamc_core::ssa::ValId {
    match i {
        SsaInstr::Add { dst, .. } | SsaInstr::Sub { dst, .. } | SsaInstr::Mul { dst, .. } => *dst,
        _ => unreachable!(),
    }
}

type Pass = fn(&mut SsaFunction);

/// What `sim::check_paths_trace_frames` returns.
type Run = (sim::Diag, Vec<sim::PathTrace>, Vec<Vec<bool>>, Vec<sim::CutFrame>);

/// The checker's side of the walk (`certcheck`).
#[derive(Default)]
struct CcCount {
    /// Identity certificates: work charged / (rows + blocks of f and g), with the function.
    work: Vec<(f64, u32, usize)>,
    codes: BTreeMap<(String, u8), u64>,
    notes: Vec<String>,
}

fn cc_tally(c: &mut CcCount, what: &str, code: u8) {
    *c.codes.entry((what.to_string(), code)).or_default() += 1;
}

/// The checker's verdict `r` on `g` against `f` with the certificate the engine emitted.
fn cc_verdict(c: &mut CcCount, what: &str, f: &SsaFunction, r: u8) {
    cc_tally(c, what, r);
    if r != VALID && c.notes.len() < 40 {
        c.notes.push(format!("{what} f{} ({} blocks): checker {r}", f.id.0, f.blocks.len()));
    }
}

/// `check(f, g, c)` from what `emit::emit_cert(f, g, c)` returned: its code is the engine's
/// (`check_structure`, then `sim::check_paths` on the same run), except that it reports
/// `REJECT_RANK` for an accepted run whose rank or trace does not fit; that code is recomputed.
fn check_of_emit(f: &SsaFunction, g: &SsaFunction, c: &CutCert, code: u8) -> u8 {
    if code == REJECT_RANK {
        check(f, g, c)
    } else {
        code
    }
}

/// The checker's mutants of `f`, checked with the identity run's certificate `e`: never
/// accepted unless the engine accepts the mutant too (it may be behaviour-preserving, e.g. an
/// unused constant).
fn cc_mutants(c: &mut CcCount, f: &SsaFunction, id: &CutCert, e: &Cert) {
    let mut muts: Vec<(&str, SsaFunction)> = Vec::new();
    'outer: for (b, blk) in f.blocks.iter().enumerate() {
        for (k, ins) in blk.instrs.iter().enumerate() {
            if let SsaInstr::ConstSmall { .. } = ins {
                let mut g = f.clone();
                if let SsaInstr::ConstSmall { val, .. } = &mut g.blocks[b].instrs[k] {
                    *val = val.wrapping_add(1);
                }
                muts.push(("const+1", g));
                break 'outer;
            }
        }
    }
    if let Some(b) = f.blocks.iter().position(|x| matches!(x.term, SsaTerm::Return(ref v) if !v.is_empty())) {
        let mut g = f.clone();
        let p = g.blocks[0].params.first().copied();
        if let SsaTerm::Return(vs) = &mut g.blocks[b].term {
            if let Some(p) = p {
                if vs[0] != p {
                    vs[0] = p;
                    muts.push(("ret param", g));
                }
            }
        }
    }
    for (what, g) in muts {
        let r = certcheck::check_ssa(f, &g, e);
        // The engine's verdict only matters when the checker accepts.
        let engine_rejects = r == VALID && check(f, &g, id) != VALID;
        let key = if engine_rejects { format!("MUTANT {what} accepted, engine rejects") } else { format!("mutant {what}") };
        cc_tally(c, &key, r);
    }
}

/// The certificate trace of an accepted run (E⁺ emission): one entry per path, barrier pairs
/// strictly increasing on both sides, every owed exit discharged, every decision but a constant
/// or a resume naming its source.
fn trace_ok(c: &mut Count, f: &SsaFunction, g: &SsaFunction, cert: &CutCert) {
    trace_ok_of(c, f, cert, sim::check_paths_trace_frames(f, g, cert));
}

/// `trace_ok` on the result of `sim::check_paths_trace_frames(f, g, cert)`.
fn trace_ok_of(c: &mut Count, f: &SsaFunction, cert: &CutCert, run: Run) {
    let (d, traces, _, frames) = run;
    let mut bad = d.code != VALID || traces.len() != cert.paths.len() || frames.len() != cert.cuts.len();
    for (live, avail) in &frames {
        bad |= live.windows(2).any(|w| w[0] >= w[1]) || avail.windows(2).any(|w| w[0] >= w[1]);
        *c.codes.entry(("frame live".to_string(), 0)).or_default() += live.len() as u64;
        *c.codes.entry(("frame avail".to_string(), 0)).or_default() += avail.len() as u64;
    }
    for t in &traces {
        for w in t.pairs.windows(2) {
            bad |= w[0].0 >= w[1].0 || w[0].1 >= w[1].1;
        }
        for dec in &t.decisions {
            bad |= match dec.kind {
                sim::DEC_CONST | sim::DEC_RESUME => false,
                sim::DEC_OWED => dec.b == sim::NONE_STEP,
                _ => dec.a == sim::NONE_STEP,
            };
        }
        for (step, dec) in &t.tgt_decisions {
            bad |= *step == sim::NONE_STEP || dec.a == sim::NONE_STEP || dec.a >= *step;
        }
        *c.codes.entry(("trace tgt decisions".to_string(), 0)).or_default() += t.tgt_decisions.len() as u64;
        *c.codes.entry(("trace pairs".to_string(), 0)).or_default() += t.pairs.len() as u64;
        *c.codes.entry(("trace decisions".to_string(), 0)).or_default() += t.decisions.len() as u64;
    }
    if bad && c.misses.len() < 30 {
        c.misses.push(format!("trace f{}: {:?}", f.id.0, traces.first()));
    }
}

fn one(c: &mut Count, cc: &mut CcCount, f: &SsaFunction) {
    c.funcs += 1;
    let id = cut::identity_cert(f);
    // `check(f, f, &id)`, with the accepted run's trace checked (`trace_ok`) from the same run.
    let r = match cut::check_structure(f, f, &id) {
        VALID => {
            let run = sim::check_paths_trace_frames(f, f, &id);
            let r = run.0.code;
            if r == VALID {
                trace_ok_of(c, f, &id, run);
            }
            r
        }
        s => s,
    };
    tally(c, "identity", r);
    // The checker on the identity certificate the engine emits. One run without a budget gives
    // the work charged and `check_ssa`'s verdict: the budgeted run is the same run up to the
    // first path whose charge exceeds the budget, where it stops with `CC_WORK`; the charge only
    // grows, so it is `CC_WORK` exactly when the total charge exceeds the budget.
    let e = emit::emit_cert(f, f, &id).1;
    if let Some(e) = &e {
        let (code, w) = certcheck::check_ssa_work(f, f, e, u64::MAX);
        let size = certcheck::work_size(f, f);
        let budgeted = if w <= certfmt::MAX_WORK_FACTOR.saturating_mul(size) { code } else { certcheck::CC_WORK };
        cc_verdict(cc, "identity", f, budgeted);
        cc.work.push((w as f64 / size as f64, f.id.0, f.blocks.len()));
    }
    if r != VALID && c.notes.len() < 30 {
        c.notes.push(format!("identity f{} ({} blocks) rejected {r}", f.id.0, f.blocks.len()));
    }
    // CFG-preserving passes.
    let passes: [(&str, Pass); 3] = [
        ("dce", |g| rewrite::dce(g)),
        ("remat", |g| {
            rewrite::remat_consts(g);
        }),
        ("schedule", |g| {
            rewrite::schedule_coalesce_adjacent_arith(g);
        }),
    ];
    for (name, pass) in passes.iter() {
        let mut g = f.clone();
        pass(&mut g);
        if g != *f {
            let (code, cert) = emit::emit_cert(f, &g, &id);
            let r = check_of_emit(f, &g, &id, code);
            tally(c, name, r);
            if r != VALID && c.notes.len() < 30 {
                c.notes.push(format!("{name} f{} rejected {r}", f.id.0));
            }
            if let Some(cert) = cert {
                cc_verdict(cc, name, f, certcheck::check_ssa(f, &g, &cert));
            }
        }
    }
    if let Some(e) = &e {
        cc_mutants(cc, f, &id, e);
    }
    if r != VALID {
        return;
    }
    // Mutations that change behaviour.
    if let Some((b, k)) = first_const_small(f) {
        let mut g = f.clone();
        if let SsaInstr::ConstSmall { val, .. } = &mut g.blocks[b].instrs[k] {
            *val = val.wrapping_add(1);
        }
        // Only meaningful when the constant is used.
        mutant(c, "const+1", f, &g);
    }
    if let Some(b) = f.blocks.iter().position(|x| matches!(x.term, SsaTerm::Branch { .. })) {
        let mut g = f.clone();
        if let SsaTerm::Branch { then_bb, then_args, else_bb, else_args, .. } = &mut g.blocks[b].term {
            if then_bb != else_bb && then_args.is_empty() && else_args.is_empty() {
                std::mem::swap(then_bb, else_bb);
                // A structurally valid certificate for the swapped `g`: `g`'s arm 0 now leads
                // to the old else block, which `f` reaches by its arm 1.
                let mut cert = cut::identity_cert(f);
                let nfail = f.blocks[b].instrs.iter().filter(|i| beamc_core::ssa::verify::instr_edge(i).is_some()).count() as u32;
                for q in cert.paths.iter_mut() {
                    if q.g_blocks.len() == 1 && q.g_blocks[0] as usize == b && q.g_arms[0] >= nfail {
                        let t = q.f_arms[0] - nfail;
                        q.f_arms[0] = nfail + (1 - t);
                        let fb = cut::block_edges(&f.blocks[b])[q.f_arms[0] as usize];
                        q.end = cut::PathEnd::Block(fb);
                    }
                }
                mutant_with(c, "swap arms", f, &g, &cert);
            }
        }
    }
    // Adjacent overflow-checked arithmetic rows swapped (what the scheduler does), with a
    // certificate that maps each failure arm to the same row's arm in `f`: accepted when both
    // fail into the same block (same-exit rule), a mutant otherwise.
    'swap: for (b, blk) in f.blocks.iter().enumerate() {
        let mut e = 0u32;
        for k in 0..blk.instrs.len().saturating_sub(1) {
            let (x, y) = (&blk.instrs[k], &blk.instrs[k + 1]);
            let ex = beamc_core::ssa::verify::instr_edge(x);
            if let (Some(tx), Some(ty)) = (overflow_of(x), overflow_of(y)) {
                let mut uy = Vec::new();
                beamc_core::ssa::verify::instr_uses(y, &mut uy);
                let dx = arith_dst(x);
                if !uy.contains(&dx) {
                    let mut g = f.clone();
                    g.blocks[b].instrs.swap(k, k + 1);
                    let mut cert = cut::identity_cert(f);
                    for q in cert.paths.iter_mut() {
                        for i in 0..q.g_blocks.len() {
                            if q.g_blocks[i] as usize == b && q.f_blocks.get(i) == Some(&(b as u32)) {
                                if q.g_arms[i] == e {
                                    q.f_arms[i] = e + 1;
                                } else if q.g_arms[i] == e + 1 {
                                    q.f_arms[i] = e;
                                }
                            }
                        }
                    }
                    if tx == ty {
                        let r = check(f, &g, &cert);
                        tally(c, "same-exit swap", r);
                        if r != VALID && c.notes.len() < 30 {
                            c.notes.push(format!("same-exit swap f{} b{b} k{k} rejected {r}", f.id.0));
                        }
                        // Soundness: `f`'s first row now fails into a fresh dead-end block of its
                        // own, so its outcome matters; the owed exit no longer matches.
                        let mut f2 = f.clone();
                        let nb = beamc_core::ssa::BlockId(f2.blocks.len() as u32);
                        f2.blocks.push(beamc_core::ssa::SsaBlock { id: nb, params: vec![], instrs: vec![], term: SsaTerm::Unreachable });
                        set_overflow(&mut f2.blocks[b].instrs[k], nb);
                        let r2 = check(&f2, &g, &cert);
                        tally(c, "other-exit owe (mutant)", r2);
                        c.mutants += 1;
                        if r2 == VALID && c.misses.len() < 30 {
                            c.misses.push(format!("other-exit owe: f{} accepted", f.id.0));
                        }
                    } else {
                        mutant_with(c, "other-exit swap", f, &g, &cert);
                    }
                    break 'swap;
                }
            }
            if ex.is_some() {
                e += 1;
            }
        }
    }
    // A binary-match read moved past a row that advances the same context: the read now sees
    // another position, so it must be rejected (the read's epoch rule, `sim::bs_read`).
    'bsread: for (b, blk) in f.blocks.iter().enumerate() {
        for k in 0..blk.instrs.len().saturating_sub(1) {
            if let (
                SsaInstr::Prim { dsts, op: PrimOp::BsGetPosition, args: ra, fail: None },
                SsaInstr::Prim { op: PrimOp::BsSkip { .. } | PrimOp::BsGet { .. } | PrimOp::BsSetPosition, args: wa, .. },
            ) = (&blk.instrs[k], &blk.instrs[k + 1])
            {
                if ra.len() == 1 && wa.first() == Some(&ra[0]) && !wa.contains(&dsts[0]) {
                    let mut g = f.clone();
                    g.blocks[b].instrs.swap(k, k + 1);
                    mutant(c, "bs read past advance", f, &g);
                    break 'bsread;
                }
            }
        }
    }
    'calls: for (b, blk) in f.blocks.iter().enumerate() {
        for (k, ins) in blk.instrs.iter().enumerate() {
            if let SsaInstr::CallDirect { dsts, exc: None, .. } = ins {
                if dsts.is_empty() {
                    let mut g = f.clone();
                    g.blocks[b].instrs.remove(k);
                    mutant(c, "drop call", f, &g);
                    break 'calls;
                }
            }
        }
    }
    for (b, blk) in f.blocks.iter().enumerate() {
        if let SsaTerm::Return(vs) = &blk.term {
            if vs.len() == 1 && !blk.params.is_empty() && blk.params[0] != vs[0] {
                let p = blk.params[0];
                if f.val_types[p.0 as usize] == f.val_types[vs[0].0 as usize] {
                    let mut g = f.clone();
                    g.blocks[b].term = SsaTerm::Return(vec![p]);
                    mutant(c, "return other", f, &g);
                    break;
                }
            }
        }
    }
}

/// Tracked `.beam` files (`git ls-files`), or every `.beam` under the tree outside `target/`.
fn beams(root: &Path) -> Vec<std::path::PathBuf> {
    let git = std::process::Command::new("git").args(["ls-files", "*.beam"]).current_dir(root).output();
    if let Ok(o) = git {
        if o.status.success() && !o.stdout.is_empty() {
            return String::from_utf8(o.stdout).unwrap().lines().map(|l| root.join(l)).collect();
        }
    }
    let mut out = Vec::new();
    let mut work = vec![root.to_path_buf()];
    while let Some(d) = work.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            let name = e.file_name();
            let name = name.to_string_lossy();
            if p.is_dir() {
                if name != "target" && !name.starts_with('.') {
                    work.push(p);
                }
            } else if name.ends_with(".beam") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// Runs `work(i)` for every `i` in `order` on up to 8 threads, each taking the next index from
/// a shared counter; the results come back indexed by `i` (as in `opt_hints_corpus`).
fn par_indexed<T: Send>(n: usize, order: &[usize], work: impl Fn(usize) -> T + Sync) -> Vec<Option<T>> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut out: Vec<Option<T>> = (0..n).map(|_| None).collect();
    std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut done = Vec::new();
                    while let Some(&i) = order.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        done.push((i, work(i)));
                    }
                    done
                })
            })
            .collect();
        for w in workers {
            for (i, r) in w.join().unwrap_or_else(|e| std::panic::resume_unwind(e)) {
                out[i] = Some(r);
            }
        }
    });
    out
}

/// The corpus files, largest first: the order modules are handed to the threads in.
fn largest_first(files: &[std::path::PathBuf]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..files.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(std::fs::metadata(&files[i]).map_or(0, |m| m.len())));
    order
}

/// `src`'s lines appended to `dst` while it has fewer than `cap` (the cap each list is filled
/// under): adding the modules' lists in corpus order gives the lists of one sequential walk.
fn append_capped(dst: &mut Vec<String>, src: Vec<String>, cap: usize) {
    for m in src {
        if dst.len() < cap {
            dst.push(m);
        }
    }
}

fn add_codes(dst: &mut BTreeMap<(String, u8), u64>, src: BTreeMap<(String, u8), u64>) {
    for (k, n) in src {
        *dst.entry(k).or_default() += n;
    }
}

impl Count {
    fn append(&mut self, o: Count) {
        self.funcs += o.funcs;
        add_codes(&mut self.codes, o.codes);
        self.mutants += o.mutants;
        append_capped(&mut self.misses, o.misses, 30);
        append_capped(&mut self.notes, o.notes, 30);
    }
}

impl CcCount {
    fn append(&mut self, o: CcCount) {
        self.work.extend(o.work);
        add_codes(&mut self.codes, o.codes);
        append_capped(&mut self.notes, o.notes, 40);
    }
}

/// One module's share of the corpus walk (all its counts start at zero).
#[derive(Default)]
struct Walk {
    loaded: bool,
    c: Count,
    cc: CcCount,
    st: cut_structure::Count,
    wf: wf_stages::Count,
    sb: same_block::Count,
}

fn walk_module(root: &Path, p: &Path, bump: &[beamc_core::ssa::ValId]) -> Walk {
    let mut w = Walk::default();
    if let Some((lifted, optimized)) = load(p, &mut w.wf) {
        w.loaded = true;
        for f in lifted.iter().chain(optimized.iter()) {
            cut_structure::one(&mut w.st, f);
            one(&mut w.c, &mut w.cc, f);
        }
        let module = p.strip_prefix(root).unwrap_or(p).display().to_string();
        same_block::check(&mut w.sb, &module, &lifted, &optimized, bump);
    }
    w
}

#[test]
fn identity_and_cfg_preserving_passes_validate() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut c = Count::default();
    let mut cc = CcCount::default();
    let mut st = cut_structure::Count::default();
    let mut wf = wf_stages::Count::default();
    let mut sb = same_block::Count::default();
    let bump = same_block::bump();
    let mut programs = 0;
    let t0 = std::time::Instant::now();
    // Modules are walked side by side, largest first; their counts are added in corpus order,
    // so every count and note list is that of one sequential walk.
    let files = beams(&root);
    let walks = par_indexed(files.len(), &largest_first(&files), |i| walk_module(&root, &files[i], &bump));
    for w in walks.into_iter().flatten() {
        programs += usize::from(w.loaded);
        c.append(w.c);
        cc.append(w.cc);
        st.funcs += w.st.funcs;
        st.identity_ok += w.st.identity_ok;
        st.corrupt_checked += w.st.corrupt_checked;
        append_capped(&mut st.misses, w.st.misses, 20);
        wf.checks += w.wf.checks;
        for (k, n) in w.wf.rejected {
            *wf.rejected.entry(k).or_default() += n;
        }
        sb.pairs += w.sb.pairs;
        sb.equal += w.sb.equal;
    }
    eprintln!("wf repo corpus: {programs} programs, {} checks, {} rejections", wf.checks, wf.rejections());
    wf.report_and_assert();
    sb.report_and_assert();
    eprintln!(
        "cut structure: {} functions, identity valid {}, {} corruptions checked, {} misses",
        st.funcs,
        st.identity_ok,
        st.corrupt_checked,
        st.misses.len()
    );
    for m in &st.misses {
        eprintln!("  MISS {m}");
    }
    assert!(st.misses.is_empty());
    assert!(st.funcs > 0);
    eprintln!("cut sim: {} functions, {} mutants, {:.1}s", c.funcs, c.mutants, t0.elapsed().as_secs_f64());
    for ((what, code), n) in &c.codes {
        eprintln!("  {what:>20} code {code:>2}: {n}");
    }
    for m in &c.notes {
        eprintln!("  NOTE {m}");
    }
    for m in &c.misses {
        eprintln!("  MISS {m}");
    }
    assert!(c.funcs > 0);
    // Identity certificates and every mutant are decided exactly.
    assert_eq!(c.codes.get(&("identity".to_string(), VALID)).copied().unwrap_or(0), c.funcs);
    assert!(c.misses.is_empty());

    // The checker against the engine's certificates.
    eprintln!("certcheck corpus: {} functions", c.funcs);
    for ((what, code), n) in &cc.codes {
        eprintln!("  {what:>40} code {code:>2}: {n}");
    }
    for m in &cc.notes {
        eprintln!("  NOTE {m}");
    }
    let mut w = cc.work.clone();
    w.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    if !w.is_empty() {
        let q = |x: f64| w[((w.len() - 1) as f64 * x) as usize].0;
        let over = w.iter().filter(|x| x.0 > certfmt::MAX_WORK_FACTOR as f64).count();
        let top = &w[w.len() - 1];
        eprintln!("  work/size (identity, {} fns): p50 {:.2}, p99 {:.2}, p99.9 {:.2}, max {:.2} (f{} {} blocks), over {}: {} ({:.3}%)",
            w.len(), q(0.5), q(0.99), q(0.999), top.0, top.1, top.2, certfmt::MAX_WORK_FACTOR, over, 100.0 * over as f64 / w.len() as f64);
        for x in w.iter().rev().take(5) {
            eprintln!("    top: {:.2} f{} ({} blocks)", x.0, x.1, x.2);
        }
    }
    let bad: u64 = cc.codes.iter().filter(|((w, code), _)| (!w.starts_with("mutant") && !w.starts_with("MUTANT") && *code != VALID) || w.starts_with("MUTANT")).map(|(_, n)| *n).sum();
    assert_eq!(bad, 0, "the checker disagrees with the engine");
}

/// bsm (`opt::bsm::hoist_starts`) through its certificate (`cert::cert_bsm_hoist`) on the
/// repo corpus, and the two heap guards of `sim` (LV G1): a heap-touching row after `g`'s
/// hoisted start, or before `f`'s start in the header, must be rejected with `REJECT_EXPR`.
#[test]
fn bsm_hoist_and_heap_guards() {
    use beamc_core::opt_verify::{cert, derive};
    use beamc_core::ssa::PrimOp;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let is_start = |i: &SsaInstr| matches!(i, SsaInstr::Prim { op: PrimOp::BsStartMatch, fail: Some(_), .. });
    // One module's counts (modules side by side, largest first, added in corpus order).
    let module = |p: &Path| -> Count {
        let mut c = Count::default();
        let Ok(bytes) = std::fs::read(p) else { return c };
        let Ok(m) = decode_module(&bytes) else { return c };
        let beam = BeamProgram { modules: vec![m] };
        let Ok(ssa) = lift_program(&beam) else { return c };
        let w = beamc_oracle::plan_program(&beam, &ssa);
        let Ok(mut run) = opt::opt_begin(&ssa, &w) else { return c };
        if run.fell_back || run.empty {
            return c;
        }
        opt::opt_fold(&mut run);
        if run.fell_back {
            return c;
        }
        opt::opt_inline(&mut run);
        for i in 0..run.p.functions.len() {
            opt::bsm::resume_known_starts(&mut run.p.functions[i]);
            opt::tco::tco(&mut run.p, i, &mut run.fx);
            let f = run.p.functions[i].clone();
            if opt::bsm::hoist_starts(&mut run.p.functions[i], &mut run.fx, i) == 0 {
                continue;
            }
            let g = run.p.functions[i].clone();
            let Some(cert) = cert::cert_bsm_hoist(&f, &g, &derive::derive_bsm_hoist(&f, &g)) else {
                tally(&mut c, "bsm no cert", 0);
                continue;
            };
            let r = check(&f, &g, &cert);
            tally(&mut c, "bsm", r);
            if r == VALID {
                trace_ok(&mut c, &f, &g, &cert);
            }
            // g: a heap row right after a hoisted start (a start row `g` has and `f`'s block lacks).
            'g: for (b, blk) in g.blocks.iter().enumerate() {
                for (k, ins) in blk.instrs.iter().enumerate() {
                    if is_start(ins) && !f.blocks[b].instrs.iter().any(|x| x == ins) {
                        let mut g2 = g.clone();
                        g2.blocks[b].instrs.insert(k + 1, SsaInstr::HeapCheck { words: 1 });
                        mutant_with(&mut c, "bsm heap after g start", &f, &g2, &cert);
                        break 'g;
                    }
                }
            }
            // f: a heap row before the header's start (both sides get it; it is a marker).
            'f: for (b, blk) in f.blocks.iter().enumerate() {
                if blk.instrs.iter().any(&is_start) && !g.blocks[b].instrs.iter().any(&is_start) {
                    let mut f2 = f.clone();
                    let mut g2 = g.clone();
                    f2.blocks[b].instrs.insert(0, SsaInstr::HeapCheck { words: 1 });
                    g2.blocks[b].instrs.insert(0, SsaInstr::HeapCheck { words: 1 });
                    mutant_with(&mut c, "bsm heap before f start", &f2, &g2, &cert);
                    break 'f;
                }
            }
        }
        c
    };
    let files = beams(&root);
    let mut c = Count::default();
    for m in par_indexed(files.len(), &largest_first(&files), |i| module(&files[i])).into_iter().flatten() {
        c.append(m);
    }
    eprintln!("bsm: {} mutants", c.mutants);
    for ((what, code), n) in &c.codes {
        eprintln!("  {what:>24} code {code:>2}: {n}");
    }
    for m in &c.misses {
        eprintln!("  MISS {m}");
    }
    assert!(c.misses.is_empty());
}
