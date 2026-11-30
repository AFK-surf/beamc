//! Self tail recursion -> loop. Every former tail call becomes a back edge into the old
//! entry block; unless that block already performs a `RedsCheck` (the lifter puts one in
//! every function entry), the back edge gets `RedsCheck { cost: 1 }` (the reduction the
//! call would have charged), so the new cycle can always be preempted (BEAM soft-RT).

use super::facts::Facts;
use super::rewrite;
use crate::ssa::{BlockId, SsaInstr, SsaProgram, SsaTerm, ValId};
use alloc::vec::Vec;

pub fn tco(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let me = p.functions[fi].id;
    if super::callgraph::is_nif_stub(&p.functions[fi]) {
        return 0;
    }
    let mut has = false;
    let mut b = 0;
    while b < p.functions[fi].blocks.len() {
        if let SsaTerm::TailCallDirect { callee, .. } = &p.functions[fi].blocks[b].term {
            if *callee == me {
                has = true;
            }
        }
        b += 1;
    }
    if !has {
        return 0;
    }
    let old_params = p.functions[fi].blocks[0].params.clone();
    let mut np: Vec<ValId> = Vec::with_capacity(old_params.len());
    let mut k = 0;
    while k < old_params.len() {
        let t = p.functions[fi].val_types[old_params[k].0 as usize];
        let fact = fx.val(fi, old_params[k]);
        np.push(rewrite::new_val(&mut p.functions[fi], fx, fi, t, fact));
        k += 1;
    }
    let f = &mut p.functions[fi];
    // The lifter already places a `RedsCheck` in the entry block; every new back edge
    // targets that block, so a second check per iteration is only needed without it.
    let mut entry_has_reds = false;
    let mut i = 0;
    while i < f.blocks[0].instrs.len() {
        if let SsaInstr::RedsCheck { .. } = f.blocks[0].instrs[i] {
            entry_has_reds = true;
        }
        i += 1;
    }
    let header = rewrite::prepend_entry(f, np.clone(), Vec::new(), np);
    let mut n: u32 = 0;
    b = 0;
    while b < f.blocks.len() {
        let t = f.blocks[b].term.clone();
        if let SsaTerm::TailCallDirect { callee, args } = t {
            if callee == me {
                if !entry_has_reds {
                    f.blocks[b].instrs.push(SsaInstr::RedsCheck { cost: 1 });
                }
                f.blocks[b].term = SsaTerm::Jump {
                    target: BlockId(header),
                    args,
                };
                n += 1;
            }
        }
        b += 1;
    }
    n
}
