//! Process-local escape & FBIP uniqueness analysis (planner). Every hint is re-checked
//! by `beamc_core::opt::escape`.

use beamc_core::opt::cfg;
use beamc_core::opt::escape as core_escape;
use beamc_core::opt::facts::Facts;
use beamc_core::ssa::{SsaInstr, SsaProgram};
use beamc_core::witness::{EscapeKind, EscapeWitness, NoEscapeParam};

/// Greatest fixpoint of non-escaping parameters (optimistic start, remove violators).
pub fn noescape_params(p: &SsaProgram) -> Vec<NoEscapeParam> {
    let mut claims = Vec::new();
    for f in &p.functions {
        if let Some(b0) = f.blocks.first() {
            for k in 0..b0.params.len() {
                if f.val_types[b0.params[k].0 as usize] == beamc_core::ssa::ValType::Term {
                    claims.push(NoEscapeParam { func: f.id, param: k as u32 });
                }
            }
        }
    }
    let live = core_escape::verify_noescape(p, &claims);
    claims.into_iter().zip(live).filter(|(_, l)| *l).map(|(c, _)| c).collect()
}

pub fn escape_hints(p: &SsaProgram, fx: &Facts, claims: &[NoEscapeParam]) -> Vec<EscapeWitness> {
    let all = vec![true; claims.len()];
    let mut out = Vec::new();
    for (fi, f) in p.functions.iter().enumerate() {
        let defs = cfg::def_sites(f);
        for blk in &f.blocks {
            let mut fresh: Vec<(beamc_core::ssa::ValId, usize)> = Vec::new();
            for ins in &blk.instrs {
                match ins {
                    SsaInstr::MakeTuple { dst, elems, .. } => {
                        if core_escape::read_only_uses(f, *dst, claims, &all) {
                            out.push(EscapeWitness { func: f.id, val: *dst, kind: EscapeKind::StackAlloc });
                        } else {
                            // FBIP: reuse an earlier dead fresh tuple of the same arity.
                            for (src, ar) in fresh.iter().rev() {
                                if *ar == elems.len() && core_escape::reuse_ok(f, &defs, *dst, *src) {
                                    out.push(EscapeWitness {
                                        func: f.id,
                                        val: *dst,
                                        kind: EscapeKind::InPlaceReuse { dead_src: *src },
                                    });
                                    break;
                                }
                            }
                        }
                        fresh.push((*dst, elems.len()));
                    }
                    SsaInstr::Send { pid, msg, .. } if pid != msg && core_escape::unique_tree(f, &defs, fx, fi, *msg) => {
                        out.push(EscapeWitness { func: f.id, val: *msg, kind: EscapeKind::MoveOnSend });
                    }
                    _ => {}
                }
            }
        }
    }
    out
}
