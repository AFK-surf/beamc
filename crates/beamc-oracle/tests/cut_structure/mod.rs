//! Route B cut certificates (`opt_verify::cut`): structural check of one function.
//!
//! For a function `f` (lifted, or after the optimizer), the identity certificate is structurally
//! valid, and each of a fixed set of corruptions of it is rejected with the expected code. The
//! corpus walk is `opt_cut_sim`'s (one load of each module for both checks).

use beamc_core::opt_verify::cut::{self, CutCert, CutInv, PathEnd, ValExpr};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::SsaFunction;

#[derive(Default)]
pub struct Count {
    pub funcs: u64,
    pub identity_ok: u64,
    pub corrupt_checked: u64,
    pub misses: Vec<String>,
}

fn expect(c: &mut Count, what: &str, f: &SsaFunction, cert: &CutCert, want: u8) {
    c.corrupt_checked += 1;
    let got = cut::check_structure(f, f, cert);
    if got != want && c.misses.len() < 20 {
        c.misses.push(format!("{what}: f{} got {got} want {want}", f.id.0));
    }
}

pub fn one(c: &mut Count, f: &SsaFunction) {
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
