//! Self tail recursion -> loop. Every former tail call becomes a back edge into the old
//! entry block. If that block can transfer control before charging reductions, each
//! replaced tail call gets its own `RedsCheck { cost: 1 }` (BEAM soft-RT).

use super::facts::Facts;
use super::rewrite;
use crate::ssa::verify::{check_args_types, instr_edge, VERIFY_OK};
use crate::ssa::{BlockId, FuncId, SsaBlock, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use alloc::vec::Vec;

/// A self tail call whose arguments fit the entry block's parameters, checked as the verifier
/// checks a `Jump` (count, ids in range, equal types). Only these become loop jumps; any other
/// self tail call stays a tail call (`wf::check_function` rejects it at the optimizer input
/// anyway; the guard keeps `tco` verify-preserving on its own).
fn is_fitting_self_tail(
    term: &SsaTerm,
    me: FuncId,
    val_types: &[ValType],
    params: &[ValId],
) -> bool {
    match term {
        SsaTerm::TailCallDirect { callee, args } => {
            *callee == me && check_args_types(val_types, params, args) == VERIFY_OK
        }
        _ => false,
    }
}

fn entry_charge_decision(instr: &SsaInstr) -> Option<bool> {
    match instr {
        SsaInstr::RedsCheck { cost } if *cost > 0 => Some(true),
        _ if instr_edge(instr).is_some() => Some(false),
        _ => None,
    }
}

fn entry_charges_all_edges(instrs: &[SsaInstr]) -> bool {
    let mut i = 0;
    while i < instrs.len() {
        if let Some(charges) = entry_charge_decision(&instrs[i]) {
            return charges;
        }
        i += 1;
    }
    false
}

fn rewrite_tail(
    block: &mut SsaBlock,
    me: FuncId,
    header: u32,
    entry_has_reds: bool,
    fits: bool,
) -> u32 {
    if let SsaTerm::TailCallDirect { callee, args } = &block.term {
        if *callee == me && fits {
            let args = args.clone();
            if !entry_has_reds {
                block.instrs.push(SsaInstr::RedsCheck { cost: 1 });
            }
            block.term = SsaTerm::Jump {
                target: BlockId(header),
                args,
            };
            return 1;
        }
    }
    0
}

pub fn tco(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let me = p.functions[fi].id;
    if super::callgraph::is_nif_stub(&p.functions[fi]) {
        return 0;
    }
    let mut has = false;
    let mut b = 0;
    while b < p.functions[fi].blocks.len() {
        has |= is_fitting_self_tail(
            &p.functions[fi].blocks[b].term,
            me,
            &p.functions[fi].val_types,
            &p.functions[fi].blocks[0].params,
        );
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
    let entry_has_reds = entry_charges_all_edges(&f.blocks[0].instrs);
    let header = rewrite::prepend_entry(f, np.clone(), Vec::new(), np);
    // Which tail calls fit the old entry (now `header`); its parameters are unchanged.
    let mut fits: Vec<bool> = Vec::with_capacity(f.blocks.len());
    b = 0;
    while b < f.blocks.len() {
        fits.push(is_fitting_self_tail(
            &f.blocks[b].term,
            me,
            &f.val_types,
            &f.blocks[header as usize].params,
        ));
        b += 1;
    }
    let mut n: u32 = 0;
    b = 0;
    while b < f.blocks.len() {
        n += rewrite_tail(&mut f.blocks[b], me, header, entry_has_reds, fits[b]);
        b += 1;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::verify::{verify_code, VERIFY_OK};
    use crate::ssa::{CallConv, SsaFunction, ValType};
    use alloc::vec;

    fn self_tail() -> SsaTerm {
        SsaTerm::TailCallDirect {
            callee: FuncId(0),
            args: vec![ValId(0)],
        }
    }

    fn check_tco(
        blocks: Vec<SsaBlock>,
        val_types: Vec<ValType>,
        tail_block: usize,
        adds_check: bool,
    ) {
        let tail_len = blocks[tail_block].instrs.len();
        let moved_tail = if tail_block == 0 {
            blocks.len()
        } else {
            tail_block
        };
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        };
        let mut p = SsaProgram {
            atom_table: vec!["loop".into()],
            functions: vec![f],
            ..SsaProgram::default()
        };
        let mut facts = Facts::all_any(&p);
        assert_eq!(verify_code(&p.functions[0]), VERIFY_OK);
        assert_eq!(tco(&mut p, 0, &mut facts), 1);
        let f = &p.functions[0];
        assert_eq!(verify_code(f), VERIFY_OK);
        let tail = &f.blocks[moved_tail];
        assert!(matches!(tail.term, SsaTerm::Jump { .. }));
        assert_eq!(tail.instrs.len(), tail_len + usize::from(adds_check));
        if adds_check {
            assert_eq!(tail.instrs[tail_len], SsaInstr::RedsCheck { cost: 1 });
        }
    }

    #[test]
    fn zero_entry_check_does_not_charge_a_tail_loop() {
        check_tco(
            vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![SsaInstr::RedsCheck { cost: 0 }],
                term: self_tail(),
            }],
            vec![ValType::Term],
            0,
            true,
        );
    }

    #[test]
    fn early_exception_edge_can_bypass_the_entry_check() {
        check_tco(
            vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![
                        SsaInstr::CallBif {
                            dst: ValId(1),
                            mod_atom: 0,
                            fun_atom: 0,
                            args: vec![ValId(0)],
                            exc: Some(BlockId(1)),
                        },
                        SsaInstr::RedsCheck { cost: 1 },
                    ],
                    term: SsaTerm::Return(vec![ValId(1)]),
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![],
                    term: self_tail(),
                },
            ],
            vec![ValType::Term; 2],
            1,
            true,
        );
    }

    #[test]
    fn charging_entry_check_covers_the_tail_loop() {
        check_tco(
            vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![SsaInstr::RedsCheck { cost: 1 }],
                term: self_tail(),
            }],
            vec![ValType::Term],
            0,
            false,
        );
    }

    fn unchanged_by_tco(blocks: Vec<SsaBlock>, val_types: Vec<ValType>) {
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        };
        let mut p = SsaProgram {
            atom_table: vec!["loop".into()],
            functions: vec![f.clone()],
            ..SsaProgram::default()
        };
        let mut facts = Facts::all_any(&p);
        assert_eq!(tco(&mut p, 0, &mut facts), 0);
        assert_eq!(p.functions[0], f);
    }

    #[test]
    fn self_tail_with_too_few_arguments_stays_a_call() {
        unchanged_by_tco(
            vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![],
                term: SsaTerm::TailCallDirect {
                    callee: FuncId(0),
                    args: vec![],
                },
            }],
            vec![ValType::Term],
        );
    }

    #[test]
    fn self_tail_with_a_mistyped_argument_stays_a_call() {
        unchanged_by_tco(
            vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![SsaInstr::ConstSmall {
                    dst: ValId(1),
                    val: 7,
                }],
                term: SsaTerm::TailCallDirect {
                    callee: FuncId(0),
                    args: vec![ValId(1)],
                },
            }],
            vec![ValType::Term, ValType::I64],
        );
    }
}
