//! Route B cut-point validator, symbolic part (`opt_verify::sim`, R2) on the repo corpus.
//!
//! For every function of every tracked `.beam` (lifted, and after the optimizer):
//! * the identity certificate of `f` against itself is accepted;
//! * CFG-preserving per-function passes (`dce`, `remat_consts`, `schedule_coalesce_adjacent_arith`)
//!   are validated with the identity certificate; acceptance is reported per pass and reject code
//!   (any rejection is incompleteness, not unsoundness, and is listed);
//! * mutations that change behaviour (a constant changed, `Branch` arms swapped, a call
//!   dropped, a returned value replaced) are rejected.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt::{self, rewrite};
use beamc_core::opt_verify::cut::{self, CutCert};
use beamc_core::opt_verify::{sim, VALID};
use beamc_core::ssa::{lift_program, SsaFunction, SsaInstr, SsaTerm, ValType};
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

type Pass = fn(&mut SsaFunction);

fn one(c: &mut Count, f: &SsaFunction) {
    c.funcs += 1;
    let id = cut::identity_cert(f);
    let r = check(f, f, &id);
    tally(c, "identity", r);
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
            let r = check(f, &g, &id);
            tally(c, name, r);
            if r != VALID && c.notes.len() < 30 {
                c.notes.push(format!("{name} f{} rejected {r}", f.id.0));
            }
        }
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

#[test]
fn identity_and_cfg_preserving_passes_validate() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut c = Count::default();
    let t0 = std::time::Instant::now();
    for p in beams(&root) {
        if let Some((lifted, optimized)) = load(&p) {
            for f in lifted.iter().chain(optimized.iter()) {
                one(&mut c, f);
            }
        }
    }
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
}
