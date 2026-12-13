//! Route B cut certificates (`opt_verify::cut`): structural check on the repo corpus.
//!
//! For every function of every tracked `.beam` (lifted, and after the optimizer), the identity
//! certificate is structurally valid, and each of a fixed set of corruptions of it is rejected
//! with the expected code.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::certcheck_mach::{in_flags, in_reg};
use beamc_core::opt;
use beamc_core::opt_verify::cut::{self, CutCert, CutInv, PathEnd, ValExpr};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::{lift_program, SsaFunction};
use std::path::Path;

fn load(p: &Path) -> Option<(Vec<SsaFunction>, Vec<SsaFunction>)> {
    let bytes = std::fs::read(p).ok()?;
    let beam = BeamProgram { modules: vec![decode_module(&bytes).ok()?] };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let out = opt::optimize_program_with_stats(&ssa, &w).ok().map(|(p, _)| p.functions).unwrap_or_default();
    Some((ssa.functions, out))
}

#[derive(Default)]
struct Count {
    funcs: u64,
    identity_ok: u64,
    corrupt_checked: u64,
    misses: Vec<String>,
}

fn expect(c: &mut Count, what: &str, f: &SsaFunction, cert: &CutCert, want: u8) {
    c.corrupt_checked += 1;
    let got = cut::check_structure(f, f, cert);
    if got != want && c.misses.len() < 20 {
        c.misses.push(format!("{what}: f{} got {got} want {want}", f.id.0));
    }
}

fn one(c: &mut Count, f: &SsaFunction) {
    c.funcs += 1;
    let id = cut::identity_cert(f);
    let r = cut::check_structure(f, f, &id);
    if r == VALID {
        c.identity_ok += 1;
    } else if c.misses.len() < 20 {
        c.misses.push(format!("identity f{} rejected {r}", f.id.0));
        return;
    }
    // `cut_rank`: identity certificates have no stutter path, so every rank is 0.
    let rk = cut::cut_rank(f, &id);
    c.corrupt_checked += 1;
    if (rk.len() != id.cuts.len() || rk.iter().any(|&r| r != 0)) && c.misses.len() < 20 {
        c.misses.push(format!("identity rank f{} {rk:?}", f.id.0));
    }
    // Dropping a path leaves an edge uncovered.
    if !id.paths.is_empty() {
        let mut x = id.clone();
        x.paths.remove(0);
        expect(c, "drop path", f, &x, cut::REJECT_COVER);
        let mut x = id.clone();
        x.paths.push(id.paths[0].clone());
        expect(c, "duplicate path", f, &x, cut::REJECT_COVER);
        // Wrong end on the first path.
        let mut x = id.clone();
        x.paths[0].end = match x.paths[0].end {
            PathEnd::Exit => PathEnd::Block(0),
            _ => PathEnd::Exit,
        };
        expect(c, "wrong end", f, &x, cut::REJECT_PATH);
        // An arm that does not exist.
        let mut x = id.clone();
        x.paths[0].g_arms[0] = u32::MAX - 2;
        expect(c, "bad arm", f, &x, cut::REJECT_PATH);
    }
    // A self-loop of one block turned into a stutter path (`f` never moves): a cycle of
    // stutter paths, rejected even though each path is valid on its own.
    let mut k = 0;
    while k < id.paths.len() {
        let q = &id.paths[k];
        if q.end == PathEnd::Block(q.g_blocks[0]) {
            let mut x = id.clone();
            x.paths[k].f_blocks = Vec::new();
            x.paths[k].f_arms = Vec::new();
            expect(c, "stutter cycle", f, &x, cut::REJECT_STUTTER_CYCLE);
            c.corrupt_checked += 1;
            if !cut::cut_rank(f, &x).is_empty() && c.misses.len() < 20 {
                c.misses.push(format!("rank of stutter cycle f{} not empty", f.id.0));
            }
            break;
        }
        k += 1;
    }
    // An acyclic stutter path a -> b (a != b): the rank strictly decreases along it.
    let mut k = 0;
    while k < id.paths.len() {
        let q = &id.paths[k];
        if let PathEnd::Block(e) = q.end {
            if e != q.g_blocks[0] {
                let mut x = id.clone();
                x.paths[k].f_blocks = Vec::new();
                x.paths[k].f_arms = Vec::new();
                let rk = cut::cut_rank(f, &x);
                let a = id.cuts.iter().position(|cp| cp.0 == q.g_blocks[0]);
                let b = id.cuts.iter().position(|cp| cp.0 == e);
                c.corrupt_checked += 1;
                let ok = match (a, b) {
                    (Some(a), Some(b)) => rk.len() == id.cuts.len() && rk[b] < rk[a],
                    _ => false,
                };
                if !ok && c.misses.len() < 20 {
                    c.misses.push(format!("rank chain f{} {rk:?}", f.id.0));
                }
                break;
            }
        }
        k += 1;
    }
    // Only the entry cut: wrong whenever some reachable block has two incoming edges, else the
    // paths now run through former cuts (still rejected).
    if f.blocks.len() > 1 {
        let mut x = id.clone();
        x.cuts.truncate(1);
        x.inv.truncate(1);
        let got = cut::check_structure(f, f, &x);
        c.corrupt_checked += 1;
        if got == VALID && c.misses.len() < 20 {
            c.misses.push(format!("entry-only cut f{} accepted", f.id.0));
        }
    }
    // Unsorted invariant entries.
    if !f.val_types.is_empty() {
        let mut x = id.clone();
        x.inv[0] = CutInv { eqs: vec![(0, ValExpr::Val(0)), (0, ValExpr::Val(0))], facts: Vec::new() };
        expect(c, "dup inv", f, &x, cut::REJECT_INV);
    }
    // No entry pair.
    let mut x = id.clone();
    x.cuts[0].1 = 1;
    expect(c, "entry pair", f, &x, cut::REJECT_CUTS);
}

/// Tracked `.beam` files (`git ls-files`), or every `.beam` under the tree outside `target/`
/// when there is no git checkout (a synced build mirror).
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
fn identity_certificates_are_structurally_valid() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut c = Count::default();
    for p in beams(&root) {
        if let Some((lifted, optimized)) = load(&p) {
            for f in lifted.iter().chain(optimized.iter()) {
                one(&mut c, f);
            }
        }
    }
    eprintln!(
        "cut structure: {} functions, identity valid {}, {} corruptions checked, {} misses",
        c.funcs,
        c.identity_ok,
        c.corrupt_checked,
        c.misses.len()
    );
    for m in &c.misses {
        eprintln!("  MISS {m}");
    }
    assert!(c.misses.is_empty());
    assert!(c.funcs > 0);
}

#[test]
fn segment_steps_must_move_forward() {
    use beamc_core::opt_verify::seg::{check_segment, Loc, SegEnd, Segment, StepKind, SymStep, Write, NONE};
    use beamc_core::ssa_sym::sym::{Arena, Node};
    let mut ar = Arena::new();
    // A branch condition the arena holds (`check_segment` checks its tree, `MachTree`).
    let fl = ar.intern(in_flags());
    let cond = ar.intern(Node::SetCC(0, fl, fl));
    let step = |kind: StepKind, next: u32| SymStep { kind, writes: Vec::new(), fails: NONE, exit: NONE, next };
    let ok = Segment {
        steps: vec![
            step(StepKind::Branch { cond, then_step: 1, else_step: 2 }, NONE),
            step(StepKind::Float, 2),
            step(StepKind::Join, 3),
            step(StepKind::End, NONE),
        ],
        ends: vec![(3, SegEnd::Unreachable)],
    };
    assert!(check_segment(&ar, &ok));
    let mut back = ok.clone();
    back.steps[2].next = 1;
    assert!(!check_segment(&ar, &back));
    let mut self_branch = ok.clone();
    self_branch.steps[0].kind = StepKind::Branch { cond, then_step: 0, else_step: 2 };
    assert!(!check_segment(&ar, &self_branch));
    let mut unlisted = ok.clone();
    unlisted.ends = Vec::new();
    assert!(!check_segment(&ar, &unlisted));
    // Flags writes: only `Sub` / `Add` / `InFlags` / clobber (P1 `FlagsW`), fail-closed.
    let r0 = ar.intern(in_reg(0));
    let r1 = ar.intern(in_reg(1));
    let allowed = [ar.intern(Node::Sub(r0, r1)), ar.intern(Node::Add(r0, r1)), ar.intern(in_flags()), NONE];
    let refused = [ar.intern(Node::And(r0, r1)), ar.intern(Node::Shift(0, r0, 1)), ar.intern(Node::Imm(0)), r0, u32::MAX - 1];
    for (v, want) in allowed.iter().map(|v| (*v, true)).chain(refused.iter().map(|v| (*v, false))) {
        let mut s = ok.clone();
        s.steps[1].writes = vec![Write { loc: Loc::Flags, val: v }];
        assert_eq!(check_segment(&ar, &s), want, "flags write node {v}");
    }
    // Other locations are not shape-checked.
    let mut reg = ok.clone();
    reg.steps[1].writes = vec![Write { loc: Loc::Reg(3), val: refused[0] }];
    assert!(check_segment(&ar, &reg));
}
