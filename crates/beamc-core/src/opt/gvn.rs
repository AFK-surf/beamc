//! Dominator-based global value numbering / CSE over pure (and repeatable checked)
//! instructions, using an open-addressing hash table on a flat `Vec` (no `HashMap`) and
//! segment-level availability (a value defined by a side-exiting instruction is not
//! available in its side-exit target).

use super::cfg::{self, DefSite};
use super::rewrite;
use crate::ssa::{SsaInstr, SsaProgram, ValId, ValType};
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Key {
    op: u8,
    ty: u8,
    a: u64,
    b: u64,
    c: u64,
}

fn ty_code(t: ValType) -> u8 {
    match t {
        ValType::Term => 0,
        ValType::I64 => 1,
        ValType::F64 => 2,
        ValType::Bool => 3,
        ValType::RawHeapPtr => 4,
    }
}

fn tc(tys: &[ValType], v: ValId) -> u8 {
    ty_code(tys[v.0 as usize])
}

fn ordered(x: ValId, y: ValId) -> (u64, u64) {
    if x.0 <= y.0 {
        (x.0 as u64, y.0 as u64)
    } else {
        (y.0 as u64, x.0 as u64)
    }
}

/// Key of a value-numberable instruction (operands already substituted).
fn key_of(tys: &[ValType], i: &SsaInstr) -> Option<(Key, ValId)> {
    match i {
        SsaInstr::ConstSmall { dst, val } => Some((
            Key {
                op: 1,
                ty: tc(tys, *dst),
                a: *val as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConstAtom { dst, atom_id } => Some((
            Key {
                op: 2,
                ty: tc(tys, *dst),
                a: *atom_id as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConstLiteral { dst, lit } => Some((
            Key { op: 17, ty: tc(tys, *dst), a: *lit as u64, b: 0, c: 0 },
            *dst,
        )),
        SsaInstr::ConstNil { dst } => Some((
            Key {
                op: 3,
                ty: tc(tys, *dst),
                a: 0,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConstFloatBits { dst, bits } => Some((
            Key {
                op: 4,
                ty: tc(tys, *dst),
                a: *bits,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        // `BoxI64` is never value-numbered: merging a cold-path box (e.g. a deopt block)
        // into a dominating hot-path box would keep the hot one alive.
        SsaInstr::BoxI64 { .. } => None,
        SsaInstr::UnboxI64 { dst, src, .. } => Some((
            Key {
                op: 6,
                ty: 1,
                a: src.0 as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::Add { dst, lhs, rhs, .. } => {
            let (a, b) = ordered(*lhs, *rhs);
            Some((
                Key {
                    op: 7,
                    ty: tc(tys, *dst),
                    a,
                    b,
                    c: 0,
                },
                *dst,
            ))
        }
        SsaInstr::Sub { dst, lhs, rhs, .. } => Some((
            Key {
                op: 8,
                ty: tc(tys, *dst),
                a: lhs.0 as u64,
                b: rhs.0 as u64,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::Mul { dst, lhs, rhs, .. } => {
            let (a, b) = ordered(*lhs, *rhs);
            Some((
                Key {
                    op: 9,
                    ty: tc(tys, *dst),
                    a,
                    b,
                    c: 0,
                },
                *dst,
            ))
        }
        SsaInstr::IntDiv { dst, lhs, rhs, .. } => Some((
            Key {
                op: 10,
                ty: tc(tys, *dst),
                a: lhs.0 as u64,
                b: rhs.0 as u64,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::IntRem { dst, lhs, rhs, .. } => Some((
            Key {
                op: 11,
                ty: tc(tys, *dst),
                a: lhs.0 as u64,
                b: rhs.0 as u64,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::CmpEq { dst, lhs, rhs } => {
            let (a, b) = ordered(*lhs, *rhs);
            Some((
                Key {
                    op: 12,
                    ty: tc(tys, *dst),
                    a,
                    b,
                    c: 0,
                },
                *dst,
            ))
        }
        SsaInstr::CmpLt { dst, lhs, rhs } => Some((
            Key {
                op: 13,
                ty: tc(tys, *dst),
                a: lhs.0 as u64,
                b: rhs.0 as u64,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::TupleGet { dst, tuple, idx } => Some((
            Key {
                op: 14,
                ty: 0,
                a: tuple.0 as u64,
                b: *idx as u64,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConsHead { dst, list } => Some((
            Key {
                op: 15,
                ty: 0,
                a: list.0 as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConsTail { dst, list } => Some((
            Key {
                op: 16,
                ty: 0,
                a: list.0 as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        _ => None,
    }
}

fn hash(k: &Key) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let parts = [k.op as u64, k.ty as u64, k.a, k.b, k.c];
    let mut i = 0;
    while i < 5 {
        h ^= parts[i];
        h = h.wrapping_mul(0x0100_0000_01b3);
        h ^= h >> 29;
        i += 1;
    }
    h
}

struct Entry {
    key: Key,
    val: ValId,
    block: u32,
    idx: u32,
}

pub fn gvn(p: &mut SsaProgram, fi: usize) -> u32 {
    let f = &mut p.functions[fi];
    // Only the block order of `cfg::build` is needed here (Track 10B).
    let rpo = cfg::rpo(f);
    let sg = cfg::build_seg(f);
    let mut cap: usize = 16;
    let mut total = 0usize;
    let mut b = 0;
    while b < f.blocks.len() {
        total += f.blocks[b].instrs.len();
        b += 1;
    }
    while cap < total * 2 + 2 {
        cap *= 2;
    }
    let mut table: Vec<u32> = Vec::new();
    table.resize(cap, 0);
    let mut entries: Vec<Entry> = Vec::new();
    let mut subst = rewrite::identity_subst(f.val_types.len());
    let mut removed: u32 = 0;
    // Removed instructions per block (`gone[b][i]`). Instructions stay at their original
    // indices until the end (availability queries use original indices and read the side
    // exit of the defining instruction, which substitution never changes), so uses are
    // substituted in place and the lists are compacted once at the end (Track 10B: the
    // former code cloned every block list and then every instruction).
    let mut gone: Vec<Vec<bool>> = Vec::new();
    gone.resize(f.blocks.len(), Vec::new());
    let mut r = 0;
    while r < rpo.len() {
        let blk_i = rpo[r] as usize;
        let n_ins = f.blocks[blk_i].instrs.len();
        let mut i = 0;
        while i < n_ins {
            super::ir::instr_subst_uses(&mut f.blocks[blk_i].instrs[i], &subst);
            if let Some((k, dst)) = key_of(&f.val_types, &f.blocks[blk_i].instrs[i]) {
                let h = hash(&k) as usize & (cap - 1);
                let mut slot = h;
                let mut found: Option<ValId> = None;
                let mut probing = true;
                while probing {
                    let e = table[slot];
                    if e == 0 {
                        probing = false;
                    } else {
                        let en = &entries[(e - 1) as usize];
                        if en.key == k
                            && sg.available(
                                f,
                                DefSite::Instr {
                                    block: en.block,
                                    idx: en.idx,
                                },
                                blk_i as u32,
                                i as u32,
                            )
                        {
                            // The first match in probe order wins; the free slot is only
                            // needed when nothing matches.
                            found = Some(en.val);
                            probing = false;
                        } else {
                            slot = (slot + 1) & (cap - 1);
                        }
                    }
                }
                match found {
                    Some(v) => {
                        subst[dst.0 as usize] = v;
                        if gone[blk_i].is_empty() {
                            gone[blk_i].resize(n_ins, false);
                        }
                        gone[blk_i][i] = true;
                        removed += 1;
                    }
                    None => {
                        entries.push(Entry {
                            key: k,
                            val: dst,
                            block: blk_i as u32,
                            idx: i as u32,
                        });
                        table[slot] = entries.len() as u32;
                    }
                }
            }
            i += 1;
        }
        r += 1;
    }
    let mut bb = 0;
    while bb < gone.len() {
        if !gone[bb].is_empty() {
            #[allow(clippy::mem_replace_with_default)]
            let mut old = core::mem::replace(&mut f.blocks[bb].instrs, Vec::new());
            let mut out = Vec::with_capacity(old.len());
            let mut i = 0;
            while i < old.len() {
                if !gone[bb][i] {
                    out.push(core::mem::replace(&mut old[i], SsaInstr::RecvRemove));
                }
                i += 1;
            }
            f.blocks[bb].instrs = out;
        }
        bb += 1;
    }
    rewrite::apply_subst(f, &mut subst);
    removed
}
