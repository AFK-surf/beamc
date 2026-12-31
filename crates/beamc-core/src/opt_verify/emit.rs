//! E⁺ certificate emission (Front K, C0 + C1): the untrusted cut-point engine (`sim`) turns an
//! accepted run of a `CutCert` into a `certfmt::Cert` for the small checker (`certcheck`).
//!
//! Nothing here is trusted: a wrong field only makes the checker reject. The fields come from
//! the engine's own run (`sim::check_paths_trace_frames`), never re-derived:
//! * per cut: `live` / `avail` (the engine's liveness and availability sets), the `MatchCtx`
//!   entries whose context claim survived the engine's greatest fixpoint as `IsCtx` claims and
//!   the others as pending contexts `(vf, vg)`; `copies` stay empty on the SSA side (the
//!   checker re-derives copy roots from `f` alone);
//! * per path: barrier pairs, `f` decisions and `g` decisions by step, and for an `Infeasible`
//!   end the start fact it contradicts;
//! * `cut_rank` (`cut::cut_rank`): longest chain of empty-`f`-walk paths from each cut.

#![allow(clippy::slow_vector_initialization)]

use super::cut::{self, CutCert, PathEnd, ValExpr, REJECT_RANK};
use super::sim;
use super::VALID;
use crate::certfmt::{Cert, Claim, ContractExt, Decision, LitKind, MachCarry, PathExt};
use crate::ssa::SsaFunction;
use alloc::vec::Vec;

fn decision(d: &sim::Decision) -> Decision {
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

fn decisions(ds: &[sim::Decision]) -> Vec<Decision> {
    let mut out: Vec<Decision> = Vec::with_capacity(ds.len());
    let mut i = 0;
    while i < ds.len() {
        out.push(decision(&ds[i]));
        i += 1;
    }
    out
}

fn tgt_decisions(ds: &[(u32, sim::Decision)]) -> Vec<(u32, Decision)> {
    let mut out: Vec<(u32, Decision)> = Vec::with_capacity(ds.len());
    let mut i = 0;
    while i < ds.len() {
        out.push((ds[i].0, decision(&ds[i].1)));
        i += 1;
    }
    out
}

/// Sort pairs ascending (insertion sort; pending lists are tiny).
fn sort_pairs(v: &mut [(u32, u32)]) {
    let mut i = 1;
    while i < v.len() {
        let x = v[i];
        let mut j = i;
        while j > 0 && v[j - 1] > x {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
        i += 1;
    }
}

/// The certificate of the engine's accepted run of `c` (`f` = src, `g` = tgt), or the engine's
/// rejection code (`cut::check_structure`, `sim`, or `REJECT_RANK`) and an empty certificate.
pub fn emit_cert(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> (u8, Option<Cert>) {
    let s = cut::check_structure(f, g, c);
    if s != VALID {
        return (s, None);
    }
    let (d, traces, ctx_mode, frames) = sim::check_paths_trace_frames(f, g, c);
    if d.code != VALID {
        return (d.code, None);
    }
    let rank = cut::cut_rank(g, c);
    if rank.len() != c.cuts.len() || traces.len() != c.paths.len() || frames.len() != c.cuts.len() {
        return (REJECT_RANK, None);
    }
    let mut contracts: Vec<ContractExt> = Vec::with_capacity(c.cuts.len());
    let mut i = 0;
    while i < c.inv.len() {
        let mut claims: Vec<Claim> = Vec::new();
        let mut pending: Vec<(u32, u32)> = Vec::new();
        let eqs = &c.inv[i].eqs;
        let mut e = 0;
        while e < eqs.len() {
            if let ValExpr::MatchCtx(u) = eqs[e].1 {
                let claimed = i < ctx_mode.len() && e < ctx_mode[i].len() && ctx_mode[i][e];
                if claimed {
                    claims.push(Claim::IsCtx(u));
                } else {
                    pending.push((u, eqs[e].0));
                }
            }
            e += 1;
        }
        sort_pairs(&mut pending);
        contracts.push(ContractExt {
            copies: Vec::new(),
            claims,
            pending,
            avail: frames[i].1.clone(),
            live: frames[i].0.clone(),
            mach: MachCarry { frame_live: false, flags: None, reds_owed: false, must_yield: false },
            mach_locs: Vec::new(),
        });
        i += 1;
    }
    let mut paths: Vec<PathExt> = Vec::with_capacity(traces.len());
    let mut p = 0;
    while p < traces.len() {
        let t = &traces[p];
        if c.paths[p].end == PathEnd::Infeasible && t.infeasible_fact == sim::NONE_STEP {
            return (REJECT_RANK, None);
        }
        paths.push(PathExt {
            pairs: t.pairs.clone(),
            decisions: decisions(&t.decisions),
            tgt_decisions: tgt_decisions(&t.tgt_decisions),
            infeasible_fact: t.infeasible_fact,
            word_premises: Vec::new(),
            derive_steps: Vec::new(),
        });
        p += 1;
    }
    (VALID, Some(Cert { cut: c.clone(), contracts, paths, cut_rank: rank }))
}
