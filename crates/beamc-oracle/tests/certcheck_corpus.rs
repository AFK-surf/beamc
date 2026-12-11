//! The small checker (`certcheck`, SSA → SSA side) against the certificates the untrusted
//! engine (`opt_verify::sim`) emits, on the repo corpus:
//! * every identity certificate `sim` accepts, and every CFG-preserving pass output it accepts,
//!   is accepted by the checker with the certificate built from `sim`'s trace (completeness
//!   of the checker against the engine on these inputs);
//! * behaviour-changing mutants checked with the unmutated run's certificate are rejected.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::certcheck;
use beamc_core::certfmt::{Cert, Claim, ContractExt, Decision, LitKind, MachCarry, PathExt};
use beamc_core::opt::{self, rewrite};
use beamc_core::opt_verify::cut::{self, CutCert, ValExpr};
use beamc_core::opt_verify::{sim, VALID};
use beamc_core::ssa::{lift_program, SsaFunction, SsaInstr, SsaTerm};
use std::collections::BTreeMap;
use std::path::Path;

fn load(p: &Path) -> Option<(Vec<SsaFunction>, Vec<SsaFunction>)> {
    let bytes = std::fs::read(p).ok()?;
    let beam = BeamProgram { modules: vec![decode_module(&bytes).ok()?] };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let out = opt::optimize_program_with_stats(&ssa, &w).ok().map(|(p, _)| p.functions).unwrap_or_default();
    Some((ssa.functions, out))
}

fn dec(d: &sim::Decision) -> Decision {
    match d.kind {
        sim::DEC_CONST => Decision::Const,
        sim::DEC_TGT_FAILS => Decision::FromTgt { step: d.a, kind: LitKind::Fails, polarity: d.polarity, negated: d.negated },
        sim::DEC_TGT_COND => Decision::FromTgt { step: d.a, kind: LitKind::Cond, polarity: d.polarity, negated: d.negated },
        sim::DEC_TGT_SWITCH => Decision::FromTgt { step: d.a, kind: LitKind::Switch(d.b), polarity: d.polarity, negated: d.negated },
        sim::DEC_OWED => Decision::Owed { target: d.a, discharged_at: d.b },
        sim::DEC_CONTRACT => Decision::FromContract { eq: d.a },
        sim::DEC_RESUME => Decision::Resume,
        _ => Decision::FromPath,
    }
}

/// The certificate the engine's accepted run of `c` yields (`None` when the engine rejects).
fn emit(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> Option<Cert> {
    if cut::check_structure(f, g, c) != VALID {
        return None;
    }
    let (d, traces, ctx_mode, frames) = sim::check_paths_trace_frames(f, g, c);
    if d.code != VALID {
        return None;
    }
    let mut contracts = Vec::new();
    for (i, (live, avail)) in frames.iter().enumerate() {
        let mut claims = Vec::new();
        let mut pending = Vec::new();
        for (e, (v, x)) in c.inv[i].eqs.iter().enumerate() {
            if let ValExpr::MatchCtx(u) = x {
                if ctx_mode.get(i).and_then(|r| r.get(e)).copied().unwrap_or(false) {
                    claims.push(Claim::IsCtx(*u));
                } else {
                    pending.push((*u, *v));
                }
            }
        }
        pending.sort();
        contracts.push(ContractExt {
            copies: Vec::new(),
            claims,
            pending,
            avail: avail.clone(),
            live: live.clone(),
            mach: MachCarry { frame_live: false, flags: None, reds_owed: false, must_yield: false },
        });
    }
    let paths = traces
        .iter()
        .map(|t| PathExt {
            pairs: t.pairs.clone(),
            decisions: t.decisions.iter().map(dec).collect(),
            tgt_decisions: t.tgt_decisions.iter().map(|(s, d)| (*s, dec(d))).collect(),
            infeasible_fact: u32::MAX,
        })
        .collect();
    Some(Cert { cut: c.clone(), contracts, paths })
}

#[derive(Default)]
struct Count {
    /// Paths per start cut, over every identity certificate.
    per_cut: Vec<u32>,
    codes: BTreeMap<(String, u8), u64>,
    notes: Vec<String>,
}

fn tally(c: &mut Count, what: &str, code: u8) {
    *c.codes.entry((what.to_string(), code)).or_default() += 1;
}

fn pair(c: &mut Count, what: &str, f: &SsaFunction, g: &SsaFunction, cert: &CutCert) -> Option<Cert> {
    let e = emit(f, g, cert)?;
    let r = certcheck::check_ssa(f, g, &e);
    tally(c, what, r);
    if r != VALID && c.notes.len() < 40 {
        c.notes.push(format!("{what} f{} ({} blocks): checker {r}", f.id.0, f.blocks.len()));
    }
    Some(e)
}

fn one(c: &mut Count, f: &SsaFunction) {
    let id = cut::identity_cert(f);
    let mut cnt: BTreeMap<u32, u32> = BTreeMap::new();
    for q in &id.paths {
        *cnt.entry(q.g_blocks[0]).or_default() += 1;
    }
    c.per_cut.extend(cnt.values().copied());
    let e = pair(c, "identity", f, f, &id);
    type Pass = fn(&mut SsaFunction);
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
            pair(c, name, f, &g, &id);
        }
    }
    // Mutants checked with the identity run's certificate: never accepted.
    if let Some(e) = e {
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
            let r = certcheck::check_ssa(f, &g, &e);
            // Accepted only if the engine accepts it too (the mutant may be behaviour-preserving,
            // e.g. an unused constant).
            let engine = cut::check_structure(f, &g, &id) == VALID && sim::check_paths(f, &g, &id) == VALID;
            let key = if r == VALID && !engine { format!("MUTANT {what} accepted, engine rejects") } else { format!("mutant {what}") };
            tally(c, &key, r);
        }
    }
}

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

#[test]
fn checker_accepts_engine_certificates_and_rejects_mutants() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut c = Count::default();
    let t0 = std::time::Instant::now();
    let mut funcs = 0u64;
    for p in beams(&root) {
        if let Some((lifted, optimized)) = load(&p) {
            for f in lifted.iter().chain(optimized.iter()) {
                funcs += 1;
                one(&mut c, f);
            }
        }
    }
    eprintln!("certcheck corpus: {funcs} functions, {:.1}s", t0.elapsed().as_secs_f64());
    for ((what, code), n) in &c.codes {
        eprintln!("  {what:>40} code {code:>2}: {n}");
    }
    for m in &c.notes {
        eprintln!("  NOTE {m}");
    }
    let mut pc = c.per_cut.clone();
    pc.sort();
    if !pc.is_empty() {
        let q = |x: f64| pc[((pc.len() - 1) as f64 * x) as usize];
        eprintln!("  paths per cut: {} cuts, p50 {}, p99 {}, p99.9 {}, p99.99 {}, max {}, >256: {}, >1024: {}",
            pc.len(), q(0.5), q(0.99), q(0.999), q(0.9999), pc[pc.len() - 1],
            pc.iter().filter(|&&x| x > 256).count(), pc.iter().filter(|&&x| x > 1024).count());
    }
    assert!(funcs > 0);
    let bad: u64 = c.codes.iter().filter(|((w, code), _)| (!w.starts_with("mutant") && !w.starts_with("MUTANT") && *code != VALID) || w.starts_with("MUTANT")).map(|(_, n)| *n).sum();
    assert_eq!(bad, 0, "the checker disagrees with the engine");
}
