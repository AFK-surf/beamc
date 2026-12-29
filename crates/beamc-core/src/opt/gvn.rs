//! Dominator-based global value numbering / CSE over pure (and repeatable checked)
//! instructions, using an open-addressing hash table on a flat `Vec` (no `HashMap`) and
//! segment-level availability (a value defined by a side-exiting instruction is not
//! available in its side-exit target).

use super::cfg::{self, DefSite};
use super::rewrite;
use crate::ssa::{PrimOp, SsaInstr, SsaProgram, TypeTest, ValId, ValType};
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

/// Whether arithmetic carries an overflow exit. It is part of the key, so a row without an
/// exit never replaces one with an exit: the replaced row's overflow branch would be lost
/// (an exit-free row's semantics do not say that it does not overflow). `IntDiv`, `IntRem`
/// and `UnboxI64` always carry their failure exit.
fn exit_code(exit: &Option<crate::ssa::BlockId>) -> u64 {
    match exit {
        Some(_) => 1,
        None => 0,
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
                ty: tc(tys, *dst),
                a: src.0 as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::Add {
            dst,
            lhs,
            rhs,
            overflow,
        } => {
            let (a, b) = ordered(*lhs, *rhs);
            Some((
                Key {
                    op: 7,
                    ty: tc(tys, *dst),
                    a,
                    b,
                    c: exit_code(overflow),
                },
                *dst,
            ))
        }
        SsaInstr::Sub {
            dst,
            lhs,
            rhs,
            overflow,
        } => Some((
            Key {
                op: 8,
                ty: tc(tys, *dst),
                a: lhs.0 as u64,
                b: rhs.0 as u64,
                c: exit_code(overflow),
            },
            *dst,
        )),
        SsaInstr::Mul {
            dst,
            lhs,
            rhs,
            overflow,
        } => {
            let (a, b) = ordered(*lhs, *rhs);
            Some((
                Key {
                    op: 9,
                    ty: tc(tys, *dst),
                    a,
                    b,
                    c: exit_code(overflow),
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
                ty: tc(tys, *dst),
                a: tuple.0 as u64,
                b: *idx as u64,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConsHead { dst, list } => Some((
            Key {
                op: 15,
                ty: tc(tys, *dst),
                a: list.0 as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::ConsTail { dst, list } => Some((
            Key {
                op: 16,
                ty: tc(tys, *dst),
                a: list.0 as u64,
                b: 0,
                c: 0,
            },
            *dst,
        )),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::TypeTest(tt),
            args,
            fail: None,
        } if dsts.len() == 1 && args.len() == 1 => Some((
            Key {
                op: 18,
                ty: tc(tys, dsts[0]),
                a: args[0].0 as u64,
                b: type_test_code(*tt),
                c: 0,
            },
            dsts[0],
        )),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::TestArity(ar),
            args,
            fail: None,
        } if dsts.len() == 1 && args.len() == 1 => Some((
            Key {
                op: 19,
                ty: tc(tys, dsts[0]),
                a: args[0].0 as u64,
                b: *ar as u64,
                c: 0,
            },
            dsts[0],
        )),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatUnbox,
            args,
            fail: None,
        } if dsts.len() == 1 && args.len() == 1 => Some((
            Key {
                op: 20,
                ty: tc(tys, dsts[0]),
                a: args[0].0 as u64,
                b: 0,
                c: 0,
            },
            dsts[0],
        )),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatFromTerm,
            args,
            fail,
        } if dsts.len() == 1 && args.len() == 1 => Some((
            Key {
                op: 21,
                ty: tc(tys, dsts[0]),
                a: args[0].0 as u64,
                b: 0,
                c: exit_code(fail),
            },
            dsts[0],
        )),
        _ => None,
    }
}

fn type_test_code(t: TypeTest) -> u64 {
    match t {
        TypeTest::Integer => 1,
        TypeTest::Float => 2,
        TypeTest::Number => 3,
        TypeTest::Atom => 4,
        TypeTest::Pid => 5,
        TypeTest::Reference => 6,
        TypeTest::Port => 7,
        TypeTest::Nil => 8,
        TypeTest::Binary => 9,
        TypeTest::Bitstring => 10,
        TypeTest::List => 11,
        TypeTest::NonEmptyList => 12,
        TypeTest::Tuple => 13,
        TypeTest::Map => 14,
        TypeTest::Function => 15,
        TypeTest::Boolean => 16,
        TypeTest::AnyNativeRecord => 17,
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
    super::fold::fold_dom_branches(f);
    removed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::verify::{VERIFY_OK, verify_code};
    use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaTerm};
    use alloc::vec;

    /// An exit-free `Add` and an `Add` with an overflow exit of the same operands never replace
    /// each other, in either order: an exit-free row first would drop the checked row's overflow
    /// branch, and a checked row first is given up to keep one key shape.
    #[test]
    fn exit_free_arithmetic_does_not_replace_checked_arithmetic() {
        let (a, b) = (ValId(0), ValId(1));
        let exit_free = SsaInstr::Add {
            dst: ValId(2),
            lhs: a,
            rhs: b,
            overflow: None,
        };
        let checked = SsaInstr::Add {
            dst: ValId(3),
            lhs: a,
            rhs: b,
            overflow: Some(BlockId(1)),
        };
        for instrs in [
            vec![exit_free.clone(), checked.clone()],
            vec![checked.clone(), exit_free.clone()],
        ] {
            let mut p = SsaProgram {
                functions: vec![SsaFunction {
                    id: FuncId(0),
                    mod_atom: 0,
                    fun_atom: 0,
                    arity: 2,
                    conv: CallConv::UnboxedWorker,
                    param_types: vec![ValType::I64, ValType::I64],
                    ret_types: vec![ValType::I64, ValType::I64],
                    val_types: vec![ValType::I64; 4],
                    blocks: vec![
                        SsaBlock {
                            id: BlockId(0),
                            params: vec![a, b],
                            instrs: instrs.clone(),
                            term: SsaTerm::Return(vec![ValId(2), ValId(3)]),
                        },
                        SsaBlock {
                            id: BlockId(1),
                            params: Vec::new(),
                            instrs: Vec::new(),
                            term: SsaTerm::Unreachable,
                        },
                    ],
                }],
                ..SsaProgram::default()
            };
            assert_eq!(gvn(&mut p, 0), 0, "instructions {instrs:?}");
            assert_eq!(p.functions[0].blocks[0].instrs, instrs);
        }
    }

    #[test]
    fn value_numbering_keeps_distinct_result_types() {
        let operand = ValId(0);
        let destinations = [ValId(1), ValId(2), ValId(3)];
        let cases = [
            (
                destinations.map(|dst| SsaInstr::UnboxI64 {
                    dst,
                    src: operand,
                    fail: BlockId(1),
                }),
                ValType::I64,
                ValType::Term,
            ),
            (
                destinations.map(|dst| SsaInstr::TupleGet {
                    dst,
                    tuple: operand,
                    idx: 0,
                }),
                ValType::Term,
                ValType::I64,
            ),
            (
                destinations.map(|dst| SsaInstr::ConsHead { dst, list: operand }),
                ValType::Term,
                ValType::I64,
            ),
            (
                destinations.map(|dst| SsaInstr::ConsTail { dst, list: operand }),
                ValType::Term,
                ValType::I64,
            ),
        ];
        for (instrs, first, second) in cases {
            let retained = instrs[..2].to_vec();
            let mut p = SsaProgram {
                functions: vec![SsaFunction {
                    id: FuncId(0),
                    mod_atom: 0,
                    fun_atom: 0,
                    arity: 1,
                    conv: CallConv::Boxed,
                    param_types: vec![ValType::Term],
                    ret_types: vec![first, second, first],
                    val_types: vec![ValType::Term, first, second, first],
                    blocks: vec![
                        SsaBlock {
                            id: BlockId(0),
                            params: vec![operand],
                            instrs: instrs.into(),
                            term: SsaTerm::Return(destinations.into()),
                        },
                        SsaBlock {
                            id: BlockId(1),
                            params: Vec::new(),
                            instrs: Vec::new(),
                            term: SsaTerm::Unreachable,
                        },
                    ],
                }],
                ..SsaProgram::default()
            };
            assert_eq!(verify_code(&p.functions[0]), VERIFY_OK);
            assert_eq!(gvn(&mut p, 0), 1, "instructions {retained:?}");
            let f = &p.functions[0];
            assert_eq!(verify_code(f), VERIFY_OK);
            assert_eq!(f.blocks[0].instrs, retained);
            assert_eq!(
                f.blocks[0].term,
                SsaTerm::Return(vec![destinations[0], destinations[1], destinations[0]])
            );
        }
    }
}
