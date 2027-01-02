//! F0-shaped functions (the shapes `erlc` emits for `module_info/0,1`, constant and
//! identity functions, BIF tail calls, `func_info` raise blocks, fall-through jumps),
//! selected for the three native targets: accepted as selected, rejected after mutation.

#![allow(clippy::needless_range_loop)]

use super::{linear_check, LinearVerdict};
use crate::lower_rt::{lower_function, LowProgram};
use crate::mach::{negate_cond, select_function, MachOp, PhysMachFunction};
use crate::ssa::{
    BlockId, CallConv, FuncId, LitNode, SsaBlock, SsaFunction, SsaInstr, SsaTerm, SwitchCase, SwitchKey, SwitchKind,
    ValId, ValType,
};
use crate::Target;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

const TARGETS: [Target; 3] = [
    Target::LinuxX86_64,
    Target::LinuxAArch64,
    Target::MacOSAArch64,
];

// Atoms: 0 = m, 1 = erlang, 2 = get_module_info, 3 = module_info, 4 = exit,
// 5 = function_clause, 6 = ok, 7 = error.
fn atoms() -> Vec<String> {
    vec![
        "m".into(),
        "erlang".into(),
        "get_module_info".into(),
        "module_info".into(),
        "exit".into(),
        "function_clause".into(),
        "ok".into(),
        "error".into(),
    ]
}

fn func(id: u32, params: Vec<ValId>, nvals: usize, blocks: Vec<SsaBlock>) -> SsaFunction {
    SsaFunction {
        id: FuncId(id),
        mod_atom: 0,
        fun_atom: 3,
        arity: params.len() as u16,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term; params.len()],
        ret_types: vec![ValType::Term],
        val_types: vec![ValType::Term; nvals],
        blocks,
    }
}

fn block(id: u32, params: Vec<ValId>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
    SsaBlock {
        id: BlockId(id),
        params,
        instrs,
        term,
    }
}

/// The F0 corpus: one function per template shape.
fn f0_functions() -> Vec<SsaFunction> {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    vec![
        // module_info() -> erlang:get_module_info(m).
        func(
            0,
            vec![],
            1,
            vec![block(
                0,
                vec![],
                vec![reds.clone(), SsaInstr::ConstAtom { dst: ValId(0), atom_id: 0 }],
                SsaTerm::TailCallBif {
                    mod_atom: 1,
                    fun_atom: 2,
                    args: vec![ValId(0)],
                },
            )],
        ),
        // module_info(X) -> erlang:get_module_info(m, X).
        func(
            1,
            vec![ValId(0)],
            2,
            vec![block(
                0,
                vec![ValId(0)],
                vec![reds.clone(), SsaInstr::ConstAtom { dst: ValId(1), atom_id: 0 }],
                SsaTerm::TailCallBif {
                    mod_atom: 1,
                    fun_atom: 2,
                    args: vec![ValId(1), ValId(0)],
                },
            )],
        ),
        // f() -> ok.   (entry reduction check elided: acyclic call-free leaf)
        func(
            2,
            vec![],
            1,
            vec![block(
                0,
                vec![],
                vec![
                    reds.clone(),
                    SsaInstr::Line { line: 3 },
                    SsaInstr::ConstAtom { dst: ValId(0), atom_id: 6 },
                ],
                SsaTerm::Return(vec![ValId(0)]),
            )],
        ),
        // f(X, Y) -> Y.
        func(
            3,
            vec![ValId(0), ValId(1)],
            2,
            vec![block(
                0,
                vec![ValId(0), ValId(1)],
                vec![reds.clone()],
                SsaTerm::Return(vec![ValId(1)]),
            )],
        ),
        // f(X) -> erlang:exit(X, X).   (direct BIF tail call: not an F0 builtin, uncovered)
        func(
            4,
            vec![ValId(0)],
            1,
            vec![block(
                0,
                vec![ValId(0)],
                vec![reds.clone()],
                SsaTerm::TailCallBif {
                    mod_atom: 1,
                    fun_atom: 4,
                    args: vec![ValId(0), ValId(0)],
                },
            )],
        ),
        // func_info raise: error(function_clause).
        func(
            5,
            vec![ValId(0)],
            2,
            vec![block(
                0,
                vec![ValId(0)],
                vec![reds.clone(), SsaInstr::ConstAtom { dst: ValId(1), atom_id: 5 }],
                // The class is the `exceptionClass` tag (1 throw, 2 error, 3 exit).
                SsaTerm::Raise {
                    class: 2,
                    reason: ValId(1),
                },
            )],
        ),
        // f(X) -> 42 via a jump: block 0 jumps to block 1 (small integer constant).
        func(
            6,
            vec![ValId(0)],
            3,
            vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![reds.clone(), SsaInstr::ConstSmall { dst: ValId(1), val: 42 }],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(1)],
                    },
                ),
                block(
                    1,
                    vec![ValId(2)],
                    vec![SsaInstr::Line { line: 9 }],
                    SsaTerm::Return(vec![ValId(2)]),
                ),
            ],
        ),
        // f(X) -> [] with a non-entry reduction check.
        func(
            7,
            vec![ValId(0)],
            2,
            vec![block(
                0,
                vec![ValId(0)],
                vec![
                    SsaInstr::Line { line: 1 },
                    SsaInstr::RedsCheck { cost: 2 },
                    SsaInstr::ConstNil { dst: ValId(1) },
                ],
                SsaTerm::Return(vec![ValId(1)]),
            )],
        ),
        // module_info(X) as `erlc` shapes it after a `func_info` block was dropped: the entry
        // jumps to the body block (fall-through, no label), which tail-calls the BIF.
        func(
            8,
            vec![ValId(0)],
            4,
            vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![reds.clone()],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(0)],
                    },
                ),
                block(
                    1,
                    vec![ValId(1)],
                    vec![SsaInstr::ConstAtom { dst: ValId(3), atom_id: 0 }],
                    SsaTerm::TailCallBif {
                        mod_atom: 1,
                        fun_atom: 2,
                        args: vec![ValId(3), ValId(1)],
                    },
                ),
            ],
        ),
        // f(_, _) -> ok through a parameterless jump.
        func(
            9,
            vec![ValId(0), ValId(1)],
            4,
            vec![
                block(
                    0,
                    vec![ValId(0), ValId(1)],
                    vec![reds.clone()],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                ),
                block(
                    1,
                    vec![],
                    vec![SsaInstr::ConstAtom { dst: ValId(3), atom_id: 6 }],
                    SsaTerm::Return(vec![ValId(3)]),
                ),
            ],
        ),
        // A `func_info` raise block reached through an empty block (0 -> 2 -> 1, all laid out
        // as one fall-through path; the propagation tail is behind a `Jmp` and its barrier).
        func(
            10,
            vec![ValId(0)],
            4,
            vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![reds.clone()],
                    SsaTerm::Jump {
                        target: BlockId(2),
                        args: vec![],
                    },
                ),
                block(
                    1,
                    vec![],
                    vec![
                        SsaInstr::Line { line: 7 },
                        SsaInstr::ConstAtom { dst: ValId(3), atom_id: 5 },
                    ],
                    SsaTerm::Raise {
                        class: 2,
                        reason: ValId(3),
                    },
                ),
                block(
                    2,
                    vec![],
                    vec![],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                ),
            ],
        ),
    ]
}

/// `erlang:exit/2` is a direct BIF but not an F0 builtin.
const NON_F0_BUILTIN_FN: usize = 4;

fn program() -> LowProgram {
    let fs = f0_functions();
    let mut functions = Vec::new();
    for f in &fs {
        functions.push(lower_function(f).expect("lower F0 function"));
    }
    LowProgram {
        atom_table: atoms(),
        functions,
        exports: vec![],
        literals: vec![],
        on_load: vec![],
        records: vec![],
    }
}

/// No function has match-context parameters.
fn no_mctx(prog: &LowProgram) -> Vec<u64> {
    vec![0; prog.functions.len()]
}

fn select(prog: &LowProgram, i: usize, t: Target) -> PhysMachFunction {
    let nothrow = vec![false; prog.functions.len()];
    select_function(prog, i, t, &[], &nothrow, false).expect("select F0 function")
}

#[test]
fn f0_functions_are_accepted_on_every_target() {
    let prog = program();
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select(&prog, i, t);
            let v = linear_check(&prog, i, t, &mf, &no_mctx(&prog));
            if i == NON_F0_BUILTIN_FN {
                assert!(matches!(v, LinearVerdict::Uncovered(_)), "fn {i} on {t:?}: {v:?}");
                continue;
            }
            assert!(v.accepted(), "fn {i} on {t:?}: {v:?}\n{:#?}", mf.ops);
        }
    }
}

#[test]
fn every_template_is_exercised() {
    let prog = program();
    let mut used = [0u32; super::table::FORM_COUNT];
    let mut absent = [0u32; 2];
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select(&prog, i, t);
            if let LinearVerdict::Accepted(st) = linear_check(&prog, i, t, &mf, &no_mctx(&prog)) {
                for k in 0..used.len() {
                    used[k] += st.uses[k];
                }
                absent[0] += st.absent[0];
                absent[1] += st.absent[1];
            }
        }
    }
    // Both optional groups are left out somewhere (leaf without probe, elided entry reds).
    assert!(absent[0] > 0 && absent[1] > 0, "{absent:?}");
    // `cold_grow` needs a frame beyond the leaf limit (not F0-reachable from these shapes).
    for k in 0..used.len() {
        // `cold_grow` needs a frame beyond the leaf limit; `tail_bif_direct` a whitelisted
        // builtin with a direct key (none in F0 yet).
        let l = super::table::form_label(k);
        // `tail_direct` is exercised by `local_tail_calls_are_accepted`.
        // `make_fun` needs a program with a closure; `tail_fun` is reachable once `ApplyFun` is admitted (`U-RT-FUN-ROWS`);
        // `const_lit` by `pointer_literals_are_walked` (a literal program).
        // `cons_get` by `cons_cells_are_read` (a cons program), `switch` by `switches_are_walked`.
        if l != "cold_grow" && l != "tail_bif_direct" && l != "tail_direct" && l != "make_fun" && l != "tail_fun" && l != "const_lit" && l != "cons_get" && l != "switch" {
            assert!(used[k] > 0, "template {} unused", super::table::form_label(k));
        }
    }
}

#[test]
fn outside_the_fragment_is_uncovered() {
    let prog = program();
    // A tail call whose callee returns a different type is not in the table.
    let mut callee = func(1, vec![ValId(0)], 1, vec![block(0, vec![ValId(0)], vec![], SsaTerm::Return(vec![ValId(0)]))]);
    callee.ret_types = vec![ValType::I64];
    callee.val_types = vec![ValType::I64];
    callee.param_types = vec![ValType::I64];
    let caller = func(
        0,
        vec![ValId(0)],
        1,
        vec![block(
            0,
            vec![ValId(0)],
            vec![SsaInstr::RedsCheck { cost: 1 }],
            SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(0)] },
        )],
    );
    let two = LowProgram {
        functions: vec![lower_function(&caller).unwrap(), lower_function(&callee).unwrap()],
        ..prog.clone()
    };
    assert!(matches!(
        super::matcher::uncovered_reason(
            &two.functions[0].ssa,
            &two.atom_table,
            &two.functions,
            &no_mctx(&two)
        ),
        Some("TailCallDirect")
    ));
    // Match-context parameters are outside F0 whatever the code is.
    let prog = program();
    let mf = select(&prog, 3, Target::LinuxX86_64);
    let mut masks = no_mctx(&prog);
    masks[3] = 1;
    assert!(matches!(
        linear_check(&prog, 3, Target::LinuxX86_64, &mf, &masks),
        LinearVerdict::Uncovered(_)
    ));
}

/// `ops[j]` is a register write whose register is dead afterwards (register liveness over
/// the op CFG; calls read every argument register, `Ret` the return register): deleting or
/// changing it is an equivalent mutant.
fn dead_write(ops: &[MachOp], j: usize, t: Target) -> bool {
    let ri = crate::mach::reg_info(t);
    let d = match ops[j] {
        MachOp::MovRR { dst, .. } | MachOp::MovRI { dst, .. } | MachOp::Load { dst, .. } => dst,
        _ => return false,
    };
    let n = ops.len();
    let mut label_at = vec![n; 1 + ops.len() * 4];
    for (i, op) in ops.iter().enumerate() {
        if let MachOp::Label(l) = op {
            if (*l as usize) >= label_at.len() {
                label_at.resize(*l as usize + 1, n);
            }
            label_at[*l as usize] = i;
        }
    }
    let bit = |r: u8| if r < 64 { 1u64 << r } else { 0 };
    let mut args = 0u64;
    for r in ri.args {
        args |= bit(*r);
    }
    let mut live_in = vec![0u64; n + 1];
    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let succs: Vec<usize> = match &ops[i] {
                MachOp::Jmp { label } => vec![label_at[*label as usize]],
                MachOp::Jcc { label, .. } => vec![i + 1, label_at[*label as usize]],
                MachOp::Ret | MachOp::TailJmpInd { .. } | MachOp::Trap => vec![],
                _ => vec![i + 1],
            };
            let mut out = 0u64;
            for s in succs {
                out |= live_in[s.min(n)];
            }
            let (rd, wr) = match *ops.get(i).unwrap() {
                MachOp::MovRR { dst, src } => (bit(src), bit(dst)),
                MachOp::MovRI { dst, .. } => (0, bit(dst)),
                MachOp::Load { dst, base, .. } => (bit(base), bit(dst)),
                MachOp::Store { src, base, .. } => (bit(src) | bit(base), 0),
                MachOp::CmpRI { a, .. } => (bit(a), 0),
                MachOp::TailJmpInd { reg } => (bit(reg) | bit(ri.s0) | args, 0),
                MachOp::Ret => (bit(ri.rets[0]), 0),
                MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::GrowStack { .. } => {
                    (args, 0)
                }
                _ => (0, 0),
            };
            let inn = rd | (out & !wr);
            if inn != live_in[i] {
                live_in[i] = inn;
                changed = true;
            }
        }
    }
    let after = if j < n { live_in[j + 1] } else { 0 };
    after & bit(d) == 0
}

/// Single-op mutants of every accepted F0 function: none may be accepted, except deleting
/// a dead `Trap` barrier (no effect on any execution).
#[test]
fn mutants_are_rejected() {
    let prog = program();
    let mut tried = 0;
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select(&prog, i, t);
            for j in 0..mf.ops.len() {
                let mut muts: Vec<(&str, PhysMachFunction)> = Vec::new();
                if !matches!(mf.ops[j], MachOp::Trap | MachOp::Label(_)) && !dead_write(&mf.ops, j, t) {
                    let mut g = mf.clone();
                    g.ops = mf.ops[..j].iter().chain(mf.ops[j + 1..].iter()).cloned().collect();
                    muts.push(("delete", g));
                }
                let mut g = mf.clone();
                let what = match &mut g.ops[j] {
                    MachOp::MovRI { imm, .. } => {
                        *imm ^= 0x10;
                        "movri.imm"
                    }
                    MachOp::MovRR { src, .. } => {
                        *src ^= 1;
                        "movrr.src"
                    }
                    MachOp::Load { off, .. } | MachOp::Store { off, .. } => {
                        *off += 8;
                        "mem.off"
                    }
                    MachOp::AluRI { imm, .. } => {
                        *imm += 1;
                        "aluri.imm"
                    }
                    MachOp::Jcc { cond, .. } => {
                        *cond = negate_cond(*cond);
                        "jcc.cond"
                    }
                    MachOp::CallFunc { func, .. } => {
                        *func ^= 1;
                        "callfunc.func"
                    }
                    MachOp::CallRt { safepoint, .. } => {
                        *safepoint ^= 1;
                        "safepoint"
                    }
                    MachOp::FrameExit { frame } | MachOp::FrameEnter { frame } => {
                        *frame += 16;
                        "frame"
                    }
                    MachOp::CmpRI { imm, .. } => {
                        *imm ^= 1;
                        "cmpri.imm"
                    }
                    MachOp::TailJmpInd { reg } => {
                        *reg ^= 1;
                        "tailjmp.reg"
                    }
                    _ => "",
                };
                if !what.is_empty() && !dead_write(&mf.ops, j, t) {
                    muts.push((what, g));
                }
                if j + 1 < mf.ops.len()
                    && !matches!(mf.ops[j], MachOp::Label(_))
                    && !matches!(mf.ops[j + 1], MachOp::Label(_))
                    && mf.ops[j] != mf.ops[j + 1]
                {
                    let mut g = mf.clone();
                    g.ops.swap(j, j + 1);
                    // Two independent data moves commute (equivalent mutant).
                    let indep = matches!(
                        (&mf.ops[j], &mf.ops[j + 1]),
                        (MachOp::MovRI { .. } | MachOp::Store { .. } | MachOp::MovRR { .. }, MachOp::MovRI { .. } | MachOp::Store { .. } | MachOp::MovRR { .. })
                    );
                    if !indep && !matches!(mf.ops[j + 1], MachOp::Trap) {
                        muts.push(("swap", g));
                    }
                }
                for (what, g) in muts {
                    tried += 1;
                    let v = linear_check(&prog, i, t, &g, &no_mctx(&prog));
                    assert!(
                        !v.accepted(),
                        "{what} mutant of op {j} ({:?}) accepted: fn {i} on {t:?}\n{:#?}",
                        mf.ops[j],
                        mf.ops
                    );
                }
            }
        }
    }
    assert!(tried > 200, "only {tried} mutants");
}

fn accepted(prog: &LowProgram, i: usize, t: Target, mf: &PhysMachFunction) -> bool {
    linear_check(prog, i, t, mf, &no_mctx(prog)).accepted()
}

/// Writes outside the allocatable / argument / return / scratch registers are rejected
/// (AArch64 x30 is the link register of a frameless function).
#[test]
fn moves_into_reserved_registers_are_rejected() {
    let prog = program();
    let t = Target::LinuxAArch64;
    let mf = select(&prog, 2, t);
    assert!(accepted(&prog, 2, t, &mf));
    let ret = mf.ops.iter().position(|op| *op == MachOp::Ret).unwrap();
    for r in [30u8, 29, 18, 16] {
        let mut g = mf.clone();
        g.ops.insert(ret, MachOp::MovRI { dst: r, imm: 7 });
        assert!(!accepted(&prog, 2, t, &g), "write to x{r} accepted");
    }
}

/// Frames must be call-site aligned, and frameless functions may not call.
#[test]
fn frame_shape_is_checked() {
    let prog = program();
    for t in TARGETS {
        let mf = select(&prog, 0, t);
        assert!(mf.frame_size != 0);
        let mut g = mf.clone();
        g.frame_size += 8;
        for op in g.ops.iter_mut() {
            if let MachOp::FrameEnter { frame } | MachOp::FrameExit { frame } = op {
                *frame += 8;
            }
        }
        assert!(
            matches!(linear_check(&prog, 0, t, &g, &no_mctx(&prog)), LinearVerdict::Mismatch { why: "misaligned frame", .. }),
            "{t:?}"
        );
        let mut h = mf.clone();
        h.frame_size = 0;
        h.ops = mf
            .ops
            .iter()
            .filter(|op| !matches!(op, MachOp::FrameEnter { .. } | MachOp::FrameExit { .. }))
            .cloned()
            .collect();
        assert!(!accepted(&prog, 0, t, &h), "frameless call accepted on {t:?}");
    }
}

#[test]
fn rendered_table_lists_every_entry() {
    let text = super::table::render_table();
    for k in 0..super::table::FORM_COUNT {
        assert!(text.contains(super::table::form_label(k)), "{}", super::table::form_label(k));
    }
}

/// `ADMITTED` is exactly the Lean `f0Builtins` list, row by row (`f0_builtins_match_the_lean_spec`);
/// `table::f0_builtin` (a scan of `ADMITTED`) accepts exactly its rows.
#[test]
fn f0_builtin_matches_the_list() {
    use super::table::{f0_builtin, ADMITTED};
    for e in ADMITTED {
        assert!(f0_builtin(e.module, e.function, e.arity), "{}:{}/{}", e.module, e.function, e.arity);
    }
    let near = [
        ("erlang", "get_module_info", 0),
        ("erlang", "get_module_info", 3),
        ("erlang", "get_module_inf", 1),
        ("erlan", "get_module_info", 1),
        ("lists", "get_module_info", 1),
        ("erlang", "module_info", 1),
        ("erlang", "display", 0),
        ("erlang", "display", 2),
        ("erlang", "displa", 1),
        ("erlang", "display_string", 1),
        ("io", "display", 1),
        ("erlang", "halt", 0),
        ("erlang", "halt", 1),
        ("erlang", "halt", 3),
        ("erlang", "hal", 2),
        ("erlang", "halts", 2),
        ("init", "halt", 2),
        ("erlang", "load_nif", 1),
        ("erlang", "load_nif", 3),
        ("erlang", "finish_loading", 1),
        ("erlang", "system_flag", 2),
        ("erlang", "finish_loading", 0),
        ("erlang", "finish_loading", 2),
        ("erlang", "system_flag", 1),
        ("erlang", "system_flag", 3),
        ("erlang", "load_module", 2),
        ("erlang", "prepare_loading", 2),
        ("erlang", "nif_error", 0),
        ("erlang", "nif_error", 2),
        ("erlang", "nif_erro", 1),
        ("ets", "nif_error", 1),
        ("erlang", "whereis", 0),
        ("erlang", "whereis", 2),
        ("erlang", "get", 2),
        ("erlang", "get_keys", 0),
        ("erlang", "node", 2),
        ("erlang", "band", 1),
        ("ets", "get", 1),
        ("erlang", "error", 0),
        ("erlang", "error", 4),
        ("erlang", "throw", 0),
        ("erlang", "raise", 3),
        ("erlang", "atom_to_list", 2),
        ("erlang", "atom_to_binary", 1),
        ("erlang", "=:=", 1),
        ("lists", "append", 2),
        ("lists", "member", 3),
        ("lists", "reverse", 1),
        ("lists", "keysearch", 2),
        ("lists", "keyfind", 2),
        ("lists", "length", 1),
        ("erlang", "length", 2),
        ("erlang", "integer_to_list", 3),
        ("lists", "subtract", 2),
        ("erlang", "--", 1),
        ("erlang", "bsl", 1),
        ("erlang", "rem", 1),
        ("maps", "merge", 3),
        // (OTP has these two, and `list_to_integer/2`, in Erlang.)
        ("maps", "to_list", 1),
        ("erlang", "list_to_integer", 1),
        ("maps", "from_list", 2),
        ("lists", "keymember", 2),
        ("erlang", "iolist_to_binary", 2),
        ("erlang", "list_to_integer", 2),
        ("erlang", "hd", 0),
        ("erlang", "hd", 2),
        ("erlang", "element", 1),
        ("erlang", "element", 3),
        ("erlang", "self", 1),
        ("lists", "hd", 1),
        ("ets", "self", 0),
        ("erlang", "list_to_atom", 2),
        ("erlang", "-", 3),
        ("erlang", "+", 3),
        ("erlang", "binary_to_integer", 2),
        ("ets", "next", 1),
        ("ets", "delete", 1),
        ("ets", "delete", 3),
        ("ets", "delete_all_objects", 1),
        ("ets", "match_delete", 2),
        ("ets", "new", 1),
        ("erlang", "make_ref", 1),
        ("erlang", "put", 2),
        ("erlang", "erase", 0),
        ("erlang", "erase", 1),
        ("persistent_term", "erase", 1),
    ];
    for (m, f, a) in near {
        assert!(!f0_builtin(m, f, a), "{m}:{f}/{a}");
    }
    assert_eq!(ADMITTED.len(), 269);
}

/// `ARG_ADMITTED`: `arg_row_from` walks exactly the rows of a name in table order; no row's name
/// is on `ADMITTED` (that would admit every argument); no row is listed twice; positions from
/// `arity` on are `Any`; every row is an OTP 29 BIF.
#[test]
fn arg_admitted_rows() {
    use super::table::{arg_row_from, f0_builtin, ArgPat, ARG_ADMITTED, ARG_ADMITTED_COUNT, ARG_PATS};
    for (i, e) in ARG_ADMITTED.iter().enumerate() {
        let mut first = arg_row_from(e.module, e.function, e.arity, 0);
        let mut seen = false;
        while let Some(j) = first {
            assert_eq!((ARG_ADMITTED[j].module, ARG_ADMITTED[j].function, ARG_ADMITTED[j].arity), (e.module, e.function, e.arity));
            seen |= j == i;
            first = arg_row_from(e.module, e.function, e.arity, j + 1);
        }
        assert!(seen, "{}:{}/{} row {i} not reached", e.module, e.function, e.arity);
        assert!(!f0_builtin(e.module, e.function, e.arity), "{}:{}/{}", e.module, e.function, e.arity);
        assert!(e.arity <= ARG_PATS);
        assert!(e.pats[e.arity..].iter().all(|p| *p == ArgPat::Any), "{}:{}", e.module, e.function);
        assert!(crate::ssa::bifs::is_otp_bif(e.module, e.function, e.arity as u32), "{}:{}", e.module, e.function);
        for o in &ARG_ADMITTED[i + 1..] {
            assert!(o != e, "{}:{} listed twice", e.module, e.function);
        }
    }
    let near = [
        ("erlang", "finish_loading", 0),
        ("erlang", "finish_loading", 2),
        ("erlang", "finish_loadin", 1),
        ("erlan", "finish_loading", 1),
        ("erlang", "system_flag", 1),
        ("erlang", "system_flag", 3),
        ("erlang", "process_flag", 3),
        ("erlang", "process_info", 1),
        ("os", "set_signal", 1),
        ("lists", "system_flag", 2),
        ("erlang", "display", 1),
    ];
    for (m, f, a) in near {
        assert_eq!(arg_row_from(m, f, a, 0), None, "{m}:{f}/{a}");
    }
    assert_eq!(arg_row_from("erlang", "finish_loading", 1, ARG_ADMITTED_COUNT), None);
}

/// Every F0 builtin is an OTP 29 BIF (`erlang:is_builtin/3`, `ssa::bifs::BIFS`): a name the
/// runtime registers but OTP implements in Erlang (`erlang:halt/0,1`) must not be admitted, or the
/// builtin-first resolution of `ApplyMfaPacked` would disagree with OTP.
#[test]
fn f0_builtins_are_otp_bifs() {
    for e in super::table::ADMITTED {
        assert!(
            crate::ssa::bifs::is_otp_bif(e.module, e.function, e.arity as u32),
            "{}:{}/{} is not an OTP 29 BIF",
            e.module,
            e.function,
            e.arity
        );
    }
    assert!(!crate::ssa::bifs::is_otp_bif("erlang", "halt", 0));
    assert!(!crate::ssa::bifs::is_otp_bif("erlang", "halt", 1));
}

/// `ADMITTED_PRIMS` is exactly the Lean `primAdmitted` list, code by code, and
/// `table::prim_admitted` accepts exactly its codes.
#[test]
fn admitted_prims_match_the_lean_spec() {
    use super::table::{prim_admitted, ADMITTED_PRIMS};
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../proofs/BeamcProofs/Spec/F0Builtins.lean"
    ));
    let start = text.find("def primAdmitted : List Nat :=").expect("primAdmitted definition");
    let body = &text[start + "def primAdmitted : List Nat :=".len()..];
    let open = body.find('[').expect("list start");
    let close = body.find(']').expect("list end");
    let lean: Vec<u32> = body[open + 1..close]
        .lines()
        .map(|l| l.split("--").next().unwrap_or(""))
        .flat_map(|l| l.split(','))
        .map(|t| t.trim())
        .filter(|t| !t.is_empty())
        .map(|t| t.parse().expect("an opcode"))
        .collect();
    let codes: Vec<u32> = ADMITTED_PRIMS.iter().map(|r| r.code).collect();
    assert_eq!(lean, codes, "ADMITTED_PRIMS differs from primAdmitted");
    for code in 0..1024u32 {
        assert_eq!(prim_admitted(code), codes.contains(&code), "code {code}");
    }
    use super::table::PrimResult;
    use crate::ssa::PrimOp;
    let ops = [
        (PrimOp::IsFunctionArity, PrimResult::Query),
        (PrimOp::HasMapFields, PrimResult::Query),
        (PrimOp::UpdateRecord { size: 0, idxs: Vec::new(), inplace: false }, PrimResult::XRegs(1)),
        (PrimOp::MapGetElements, PrimResult::XRegsTail),
        (PrimOp::MapPutAssoc, PrimResult::XRegs(1)),
        (PrimOp::MapPutExact, PrimResult::XRegs(1)),
        (PrimOp::GetException, PrimResult::XRegs(3)),
        (PrimOp::ReRaise, PrimResult::XRegs(0)),
        (PrimOp::BsCreateBin { unit: 8, segments: Vec::new() }, PrimResult::XRegs(1)),
        (PrimOp::NifStart, PrimResult::Query),
    ];
    assert_eq!(ADMITTED_PRIMS.len(), ops.len());
    for (r, (op, res)) in ADMITTED_PRIMS.iter().zip(ops) {
        assert_eq!(r.code, crate::encode::prim_key(&op).0, "{op:?}");
        assert_eq!(r.result, res, "{op:?}");
        assert_eq!(r.barrier, super::table::BAR_PRIM, "code {}", r.code);
    }
}

/// The primitive codes the Lean row `RowSem.prim` tells apart are the encoder's.
#[test]
fn prim_codes_match_the_lean_row() {
    use crate::ssa::PrimOp;
    let text = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/BeamcProofs/Sim/MachEv.lean"));
    for (name, op) in [
        ("primIsFunctionArity", PrimOp::IsFunctionArity),
        ("primHasMapFields", PrimOp::HasMapFields),
        ("primUpdateRecord", PrimOp::UpdateRecord { size: 0, idxs: Vec::new(), inplace: false }),
        ("primMapGetElements", PrimOp::MapGetElements),
        ("primMapPutAssoc", PrimOp::MapPutAssoc),
        ("primMapPutExact", PrimOp::MapPutExact),
        ("primGetException", PrimOp::GetException),
        ("primReRaise", PrimOp::ReRaise),
        ("primBsCreateBin", PrimOp::BsCreateBin { unit: 8, segments: Vec::new() }),
        ("primNifStart", PrimOp::NifStart),
    ] {
        let line = alloc::format!("def {name} : Nat := {}\n", crate::encode::prim_key(&op).0);
        assert!(text.contains(&line), "MachEv.lean has no {line:?}");
    }
}

/// Every F0 builtin resolves builtin-first (`ssa::bifs::bif_first`, which the runtime's
/// `exports::bif_first_key` calls): `RowSem.applyFun`'s export arm and `resolveMfa` take an
/// admitted builtin before the program's export of the same name (`Sim/MachEv.lean` `resolveMfa`);
/// an admitted name that is not `bif_first` would make the runtime return the export's x-entry
/// instead.
#[test]
fn f0_builtins_are_bif_first() {
    for e in super::table::ADMITTED {
        assert!(
            crate::ssa::bifs::bif_first(e.module, e.function, e.arity as u32),
            "{}:{}/{} is admitted but not bif_first",
            e.module,
            e.function,
            e.arity
        );
    }
    // The argument-row names reach the MFA loop's builtin arm too (`resolveMfa`'s
    // `F0Builtin ∨ F0ArgBuiltin`), so they must also resolve BIF first.
    for e in super::table::ARG_ADMITTED {
        assert!(
            crate::ssa::bifs::bif_first(e.module, e.function, e.arity as u32),
            "{}:{}/{} has argument rows but is not bif_first",
            e.module,
            e.function,
            e.arity
        );
    }
}

#[test]
fn f0_builtins_match_the_lean_spec() {
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../proofs/BeamcProofs/Spec/F0Builtins.lean"
    ));
    let start = text.find("def f0Builtins").expect("f0Builtins definition");
    let body = &text[start..];
    let open = body.find('[').expect("list start");
    let close = body.find(']').expect("list end");
    let list = &body[open + 1..close];
    let mut lean: Vec<(String, String, usize)> = Vec::new();
    for tuple in list.split(')') {
        let t = tuple.trim().trim_start_matches(',').trim().trim_start_matches('(');
        if t.is_empty() {
            continue;
        }
        let parts: Vec<&str> = t.split(',').map(|p| p.trim()).collect();
        assert_eq!(parts.len(), 3, "tuple {t:?}");
        lean.push((
            parts[0].trim_matches('"').into(),
            parts[1].trim_matches('"').into(),
            parts[2].parse().expect("arity"),
        ));
    }
    // Reverse check: every tuple literal of the list was collected.
    assert_eq!(list.matches("(\"").count(), lean.len(), "unparsed tuples in f0Builtins");
    let rust = super::table::ADMITTED;
    assert_eq!(lean.len(), rust.len(), "{lean:?} vs {rust:?}");
    for (i, (m, f, a)) in lean.iter().enumerate() {
        assert_eq!((m.as_str(), f.as_str(), *a), (rust[i].module, rust[i].function, rust[i].arity), "entry {i}");
    }
}

#[test]
fn sync_builtins_match_the_lean_spec() {
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../proofs/BeamcProofs/Spec/F0Builtins.lean"
    ));
    let start = text.find("def f0SyncBuiltins").expect("f0SyncBuiltins definition");
    let body = &text[start..];
    let open = body.find('[').expect("list start");
    let close = body.find(']').expect("list end");
    let list = &body[open + 1..close];
    let mut lean: Vec<(String, String, usize)> = Vec::new();
    for tuple in list.split(')') {
        let t = tuple.trim().trim_start_matches(',').trim().trim_start_matches('(');
        if t.is_empty() {
            continue;
        }
        let parts: Vec<&str> = t.split(',').map(|p| p.trim()).collect();
        assert_eq!(parts.len(), 3, "tuple {t:?}");
        lean.push((
            parts[0].trim_matches('"').into(),
            parts[1].trim_matches('"').into(),
            parts[2].parse().expect("arity"),
        ));
    }
    assert_eq!(list.matches("(\"").count(), lean.len(), "unparsed tuples in f0SyncBuiltins");
    let rust = super::table::SYNC_ADMITTED;
    assert_eq!(lean.len(), rust.len(), "{lean:?} vs {rust:?}");
    for (i, (m, f, a)) in lean.iter().enumerate() {
        assert_eq!((m.as_str(), f.as_str(), *a), (rust[i].module, rust[i].function, rust[i].arity), "sync entry {i}");
        assert!(super::table::sync_builtin(m, f, *a), "sync_builtin missing {m}:{f}/{a}");
    }
}

/// `direct_bif::INLINE_BIFS` mirrors the patterns of the selector's `inline_call` match row by row: the default
/// build's inline forms. What an arm answers is not read: under `no_tables` `inline_call` returns `None` for all.
#[test]
fn inline_bifs_match_the_selector() {
    let text = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/mach/inline_bif.rs"));
    let start = text.find("fn inline_call").expect("inline_call");
    let body = &text[start..];
    let end = body.find("\n}\n").expect("end of inline_call");
    let body = &body[..end];
    let mut sel: Vec<(String, String, usize)> = Vec::new();
    for line in body.lines() {
        let line = line.trim();
        if !line.starts_with("(\"") || !line.contains("=>") {
            continue;
        }
        let pats = &line[..line.find("=>").unwrap()];
        for pat in pats.split('|') {
            let t = pat.trim().trim_start_matches('(').trim_end_matches(')');
            let parts: Vec<&str> = t.split(',').map(|p| p.trim()).collect();
            assert_eq!(parts.len(), 3, "pattern {t:?}");
            sel.push((
                parts[0].trim_matches('"').into(),
                parts[1].trim_matches('"').into(),
                parts[2].parse().expect("arity"),
            ));
        }
    }
    // Reverse check: every tuple literal of the function was collected.
    assert_eq!(body.matches("(\"").count(), sel.len(), "unparsed patterns in inline_call");
    let table = crate::abi_names::direct_bif::INLINE_BIFS;
    assert_eq!(sel.len(), table.len(), "{sel:?}");
    for (i, (m, f, a)) in sel.iter().enumerate() {
        assert_eq!((m.as_str(), f.as_str(), *a), table[i], "row {i}");
    }
}

/// `direct_bif::is_inline_bif` (written out row by row) agrees with `INLINE_BIFS`: every row
/// is in, and the same names at another arity, or with one name changed, are not (unless that
/// is a row too).
#[test]
fn is_inline_bif_matches_the_table() {
    use crate::abi_names::direct_bif::{is_inline_bif, INLINE_BIFS};
    let row = |m: &str, f: &str, a: usize| INLINE_BIFS.iter().any(|&(rm, rf, ra)| rm == m && rf == f && ra == a);
    for &(m, f, a) in INLINE_BIFS.iter() {
        assert!(is_inline_bif(m, f, a), "{m}:{f}/{a}");
        for a2 in 0..5 {
            assert_eq!(is_inline_bif(m, f, a2), row(m, f, a2), "{m}:{f}/{a2}");
        }
        for &(m2, f2, _) in INLINE_BIFS.iter() {
            assert_eq!(is_inline_bif(m2, f, a), row(m2, f, a), "{m2}:{f}/{a}");
            assert_eq!(is_inline_bif(m, f2, a), row(m, f2, a), "{m}:{f2}/{a}");
        }
        let longer = alloc::format!("{f}x");
        assert!(!is_inline_bif(m, &longer, a));
        let shorter = &f[..f.len() - 1];
        assert_eq!(is_inline_bif(m, shorter, a), row(m, shorter, a), "{m}:{shorter}/{a}");
    }
}

/// An unsaved callee-saved register may not be written at all: spilling it to a plain
/// slot around a collecting call and reloading it would hand the caller a stale root.
#[test]
fn unsaved_callee_saved_registers_are_not_spilled_across_calls() {
    let prog = program();
    for t in TARGETS {
        let mf = select(&prog, 0, t);
        assert!(accepted(&prog, 0, t, &mf));
        assert_eq!(mf.saved_csr_mask, 0);
        let csr = crate::mach::csr_regs(t)[0];
        let sp = crate::mach::reg_info(t).sp;
        let call = mf
            .ops
            .iter()
            .position(|op| matches!(op, MachOp::CallRt { .. }))
            .expect("yield call");
        // The yield fragment: park the CSR in slot 0, call, reload it.
        let mut g = mf.clone();
        g.ops.insert(call + 1, MachOp::Load { dst: csr, base: sp, off: 0 });
        g.ops.insert(call, MachOp::Store { src: csr, base: sp, off: 0 });
        assert!(!accepted(&prog, 0, t, &g), "CSR spill/reload accepted on {t:?}");
        // Writing the CSR at all is rejected too.
        let mut h = mf.clone();
        h.ops.insert(call, MachOp::MovRR { dst: csr, src: csr });
        assert!(!accepted(&prog, 0, t, &h), "CSR write accepted on {t:?}");
    }
}

/// No cycle of edges without code is accepted: the Lean side's `RowCert.rank`
/// (`proofs/BeamcProofs/Sim/F0/HopRows.lean`) orders the rows whose Mach instance is empty, and a
/// cycle of them would leave the op at its boundary matched by no template. The certificate checks
/// the rank (`cert.rs`, reasons 4, 7 and 16); the matcher refuses the cycles below before that. SSA
/// `b0: jump b1; b1: jump b1` is rejected as selected (its loop check's cold fragment jumps to a
/// block), with the back edge's code removed (block 1 then has no label), and without the
/// loop's reduction check (the liveness / safepoint certificate rejects a loop without one).
#[test]
fn empty_instance_cycles_are_rejected() {
    use crate::lower_rt::LowFunction;
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let looped = func(
        0,
        vec![],
        0,
        vec![
            block(0, vec![], vec![reds], SsaTerm::Jump { target: BlockId(1), args: vec![] }),
            block(1, vec![], vec![], SsaTerm::Jump { target: BlockId(1), args: vec![] }),
        ],
    );
    let lowered = LowProgram {
        atom_table: atoms(),
        functions: vec![lower_function(&looped).expect("lower the loop")],
        exports: vec![],
        literals: vec![],
        on_load: vec![],
        records: vec![],
    };
    let raw = LowProgram {
        functions: vec![LowFunction { ssa: looped.clone(), safepoints: vec![] }],
        ..lowered.clone()
    };
    for t in TARGETS {
        let mf = select(&lowered, 0, t);
        let v = linear_check(&lowered, 0, t, &mf, &no_mctx(&lowered));
        assert!(
            matches!(v, LinearVerdict::Mismatch { why: "cold fragment jumps to a block", .. }),
            "{t:?} as selected: {v:?}\n{:#?}",
            mf.ops
        );
        // Every op that binds block 1's label or branches to it dropped.
        let mut g = mf.clone();
        g.ops = mf
            .ops
            .iter()
            .filter(|op| {
                !matches!(op, MachOp::Label(1) | MachOp::Jmp { label: 1 } | MachOp::Jcc { label: 1, .. })
            })
            .cloned()
            .collect();
        // Each variant is rejected for its own reason, not the base's.
        let v = linear_check(&lowered, 0, t, &g, &no_mctx(&lowered));
        assert!(
            matches!(v, LinearVerdict::Mismatch { why: "jump target code not found", .. }),
            "{t:?}: {v:?}\n{:#?}",
            g.ops
        );
        let v = linear_check(&raw, 0, t, &g, &no_mctx(&raw));
        assert!(
            matches!(v, LinearVerdict::Mismatch { why: "liveness / safepoint certificate rejected", .. }),
            "{t:?}: {v:?}\n{:#?}",
            g.ops
        );
    }
}

/// An edge without code into a block already walked is rejected by the walk itself
/// (`matcher.rs` `edge`, the unlabelled-target arm): `b0: jump b1; b1: jump b1`, lowered (both
/// blocks get their reduction check), with hand-laid x86-64 code in which both checks rejoin at
/// internal labels and `b1`'s back edge has no code.
#[test]
fn empty_edge_into_a_walked_block_is_rejected() {
    use crate::mach::{AluOp, Cond, RtSym};
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let looped = func(
        0,
        vec![],
        0,
        vec![
            block(0, vec![], vec![reds], SsaTerm::Jump { target: BlockId(1), args: vec![] }),
            block(1, vec![], vec![], SsaTerm::Jump { target: BlockId(1), args: vec![] }),
        ],
    );
    let prog = LowProgram {
        atom_table: atoms(),
        functions: vec![lower_function(&looped).expect("lower the loop")],
        exports: vec![],
        literals: vec![],
        on_load: vec![],
        records: vec![],
    };
    let t = Target::LinuxX86_64;
    let mut g = select(&prog, 0, t);
    assert_eq!(g.frame_size, 0);
    g.ops = vec![
        MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 },
        MachOp::Jcc { cond: Cond::Le, label: 10 },
        MachOp::Label(11),
        MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 },
        MachOp::Jcc { cond: Cond::Le, label: 12 },
        MachOp::Label(13),
        MachOp::Trap,
        MachOp::Label(10),
        MachOp::MovRR { dst: 7, src: 15 },
        MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
        MachOp::Jmp { label: 11 },
        MachOp::Label(12),
        MachOp::MovRR { dst: 7, src: 15 },
        MachOp::CallRt { sym: RtSym::Yield, safepoint: 1 },
        MachOp::Jmp { label: 13 },
    ];
    g.num_labels = 14;
    let v = linear_check(&prog, 0, t, &g, &no_mctx(&prog));
    assert!(
        matches!(v, LinearVerdict::Mismatch { why: "jump target code not found", .. }),
        "{v:?}\n{:#?}",
        g.ops
    );
}

/// The x86-64 selection of `module_info/0` (function 0) is the code transcribed into the Lean
/// non-vacuity witness `ops0` (`proofs/BeamcProofs/Sim/F0/Witness.lean`); change both together.
#[test]
fn module_info0_selection_is_the_lean_witness() {
    // `module_info/0` of the F0 sample (tests/fixtures/f0/f0.beam), function 1 of the lowered
    // program: the Lean witness (proofs/BeamcProofs/Sim/F0/Witness.lean) is stated on the same
    // function from the shared run data (`stF0`, Top/F0/RunData.lean, `ops0_shared`).
    use crate::beam::{self, BeamProgram};
    use crate::mach::{AluOp, Cond, RtSym};
    let bytes: &[u8] = include_bytes!("../../../../../tests/fixtures/f0/f0.beam");
    let mut module = beam::decode_module(bytes).expect("decode");
    let _ = beam::take_reflection_chunks(&mut module);
    let core = crate::ssa::lift_program(&BeamProgram {
        modules: vec![module],
    })
    .expect("lift");
    // The certified build's path: no optimizer, the `wf` check, `lower_rt`, then
    // `select_and_validate_with_external` with the run's `extra_external` (empty for f0:
    // tests/fixtures/f0/f0-trace.txt `EXTRA`).
    crate::opt::wf::check_program(&core).expect("wf");
    let prog = crate::lower_rt::lower_program(&core, Target::LinuxX86_64).expect("lower");
    let f = &prog.functions[1].ssa;
    assert_eq!(prog.atom_table[f.mod_atom as usize], "f0");
    assert_eq!(prog.atom_table[f.fun_atom as usize], "module_info");
    assert_eq!((f.mod_atom, f.fun_atom, f.arity), (31, 33, 0));
    // Base row 4 of module `f0`: function 0 (`f/0`) has 4 rows (an instruction or terminator each).
    let mut base = 0usize;
    for b in &prog.functions[0].ssa.blocks {
        base += b.instrs.len() + 1;
    }
    assert_eq!(base, 4);
    let w = crate::witness::ProgramWitness::default();
    let mach = crate::mach::select_and_validate_with_external(&prog, Target::LinuxX86_64, &w.regalloc, &[])
        .expect("certified selection");
    let mf = mach.functions[1].clone();
    let enc = crate::abi::encode_atom(31);
    assert_eq!(prog.atom_table[31], "f0");
    assert_eq!(enc, 1995);
    let expected = vec![
        MachOp::FrameEnter { frame: 8 },
        MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 },
        MachOp::Jcc { cond: Cond::Le, label: 5 },
        MachOp::Label(6),
        MachOp::MovRI { dst: 0, imm: enc },
        MachOp::Store { src: 0, base: 15, off: crate::abi::CTX_OFF_X_REGS },
        MachOp::MovRI { dst: 6, imm: 4297195545 },
        MachOp::CallFunc { func: 4294967292, safepoint: 1 },
        MachOp::CmpRI { a: 0, imm: 0 },
        MachOp::Jcc { cond: Cond::Eq, label: 2 },
        MachOp::FrameExit { frame: 8 },
        MachOp::TailJmpInd { reg: 0 },
        MachOp::Trap,
        MachOp::Label(5),
        MachOp::MovRR { dst: 7, src: 15 },
        MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
        MachOp::Jmp { label: 6 },
        MachOp::Label(2),
        MachOp::MovRI { dst: 0, imm: 19 },
        MachOp::FrameExit { frame: 8 },
        MachOp::Ret,
    ];
    assert_eq!(mf.ops, expected);
    assert_eq!((mf.frame_size, mf.saved_csr_mask), (8, 0));
    assert!(accepted(&prog, 1, Target::LinuxX86_64, &mf));
    // The packed MFA is erlang:get_module_info/1 (atoms 25, 34; arity 1), Lean's `unpack0`.
    assert_eq!(prog.atom_table[25], "erlang");
    assert_eq!(prog.atom_table[34], "get_module_info");
    assert_eq!(4297195545u64, (1u64 << 32) | (34 << 16) | 25);
    // The Lean certificate `fc0` (base row 4 of module `f0`): `opAt` = row 4 (RedsCheck) at op 1,
    // rows 5 (the jump to b1, no code), 6 (ConstAtom) and 7 (TailCallBif) at op 4; `loc` = v1
    // at row 7 is the immediate `ENC 'f0'`.
    let op_at = [1usize, 4, 4, 4];
    assert_eq!(mf.ops[op_at[0] - 1], MachOp::FrameEnter { frame: 8 });
    assert!(matches!(mf.ops[op_at[0]], MachOp::AluRI { op: AluOp::Sub, .. }));
    // Row 4's instance ends with its rejoin label; the jump and the constant rows have no code.
    assert_eq!(mf.ops[op_at[1] - 1], MachOp::Label(6));
    assert_eq!((op_at[2], op_at[3]), (op_at[1], op_at[1]));
    // v1 is never kept: the tail call's moves materialise `ENC 'f0'` into x0.
    assert_eq!(mf.ops[op_at[3]], MachOp::MovRI { dst: 0, imm: enc });
}

/// A program of `fs` (ids = indices).
fn program_of(fs: &[SsaFunction]) -> LowProgram {
    LowProgram {
        functions: fs.iter().map(|f| lower_function(f).expect("lower")).collect(),
        ..program()
    }
}

/// `f0(x, y) -> f1(y, x)` and `f1(a, b) -> a` (another module): a direct tail call
/// (`tail_direct`), and
/// `f2(a, b) -> f2(b, a)` with a charged entry: the self loop the selector compiles as `Jmp 0`,
/// outside the table (uncovered).
fn tail_program() -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let f0 = func(
        0,
        vec![ValId(0), ValId(1)],
        2,
        vec![block(
            0,
            vec![ValId(0), ValId(1)],
            vec![reds.clone()],
            SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(1), ValId(0)] },
        )],
    );
    // `f1` is in another module: a closed-world remote call, still a direct tail jump.
    let mut f1 = func(
        1,
        vec![ValId(0), ValId(1)],
        2,
        vec![block(0, vec![ValId(0), ValId(1)], vec![reds.clone()], SsaTerm::Return(vec![ValId(0)]))],
    );
    f1.mod_atom = 7;
    let f2 = func(
        2,
        vec![ValId(0), ValId(1)],
        2,
        vec![block(
            0,
            vec![ValId(0), ValId(1)],
            vec![reds],
            SsaTerm::TailCallDirect { callee: FuncId(2), args: vec![ValId(1), ValId(0)] },
        )],
    );
    program_of(&[f0, f1, f2])
}

/// Block 0 of `framed_program`'s `f0`: a jump to block 1 with the parameters.
fn jump_block(params: &[ValId]) -> SsaBlock {
    block(0, params.to_vec(), vec![], SsaTerm::Jump { target: BlockId(1), args: params.to_vec() })
}

/// Six parameters live across a reduction check that is not the entry's: its yield spills them
/// into the frame (`f0` has a frame and StackMap rows). `f0` tail-calls `f1` with them rotated,
/// `f1` tail-calls `f0` back.
fn framed_program() -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let params: Vec<ValId> = (0..6).map(ValId).collect();
    let inner: Vec<ValId> = (6..12).map(ValId).collect();
    let mut rotated = inner.clone();
    rotated.rotate_left(1);
    let f0 = func(
        0,
        params.clone(),
        12,
        vec![
            jump_block(&params),
            block(1, inner, vec![reds.clone()], SsaTerm::TailCallDirect { callee: FuncId(1), args: rotated }),
        ],
    );
    let f1 = func(1, params.clone(), 6, vec![block(0, params.clone(), vec![reds], SsaTerm::TailCallDirect { callee: FuncId(0), args: params })]);
    program_of(&[f0, f1])
}

/// A `SavedCsrMask` StackMap entry with mask `m`.
fn mask_root(m: i16) -> crate::abi::StackMapRoot {
    use crate::abi::{GcLocKind, GcRootKind, StackMapRoot};
    StackMapRoot { loc_kind: GcLocKind::SavedCsrMask, root_kind: GcRootKind::TaggedTerm, reg_or_slot: m }
}

/// A framed function's StackMap rows with a saved-CSR mask: each row carries the function's mask
/// once (`SavedCsrMask`, the entry the linear checker accepts as the frame's metadata, not as a
/// term root), and reason 71 refuses a row with the mask changed, missing or doubled, and a call
/// naming a row before the frame is up.
#[test]
fn saved_csr_mask_rows_are_checked() {
    use crate::abi::{GcRootKind, StackMapRoot};
    use crate::mach_verify::cert::check_func_cert;
    let prog = framed_program();
    let mut checked = 0;
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let plain = select(&prog, i, t);
            if plain.frame_size == 0 || plain.safepoints.is_empty() || plain.saved_csr_mask != 0 {
                continue;
            }
            checked += 1;
            // The function saving its first CSR, every row carrying the mask.
            let mut mf = plain.clone();
            mf.saved_csr_mask = 1;
            for sp in mf.safepoints.iter_mut() {
                sp.roots.push(mask_root(1));
            }
            let mut cert = None;
            let v = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
            assert!(matches!(v, LinearVerdict::Accepted(_)), "fn {i} on {t:?}: {v:?}");
            let c = cert.expect("certificate");
            let ok = check_func_cert(&prog, i, t, &mf, &c).map_err(|e| e.why);
            assert!(ok != Err(71) && ok != Err(65) && ok != Err(70), "fn {i} on {t:?}: {ok:?}");
            let mut changed = mf.clone();
            changed.safepoints[0].roots = plain.safepoints[0].roots.clone();
            changed.safepoints[0].roots.push(mask_root(3));
            assert_eq!(check_func_cert(&prog, i, t, &changed, &c).map_err(|e| e.why), Err(71), "fn {i} on {t:?}");
            let mut missing = mf.clone();
            missing.safepoints[0].roots = plain.safepoints[0].roots.clone();
            assert_eq!(check_func_cert(&prog, i, t, &missing, &c).map_err(|e| e.why), Err(71), "fn {i} on {t:?}");
            let mut doubled = mf.clone();
            doubled.safepoints[0].roots.push(mask_root(1));
            assert_eq!(check_func_cert(&prog, i, t, &doubled, &c).map_err(|e| e.why), Err(71), "fn {i} on {t:?}");
            let mut untagged = mf.clone();
            untagged.safepoints[0].roots = plain.safepoints[0].roots.clone();
            untagged.safepoints[0].roots.push(StackMapRoot { root_kind: GcRootKind::RawHeapPtr, ..mask_root(1) });
            assert_eq!(check_func_cert(&prog, i, t, &untagged, &c).map_err(|e| e.why), Err(71), "fn {i} on {t:?}");
            // A row named before the frame is up: the collector would redirect the callers' CSRs
            // into a save area that does not exist yet.
            let mut early = mf.clone();
            let mut ops = vec![MachOp::CallRt { sym: crate::mach::RtSym::Yield, safepoint: 0 }];
            ops.extend(mf.ops.iter().cloned());
            early.ops = ops;
            assert_eq!(check_func_cert(&prog, i, t, &early, &c).map_err(|e| e.why), Err(71), "fn {i} on {t:?}");
            // Without a mask, no row carries one.
            let mut stray = plain.clone();
            stray.safepoints[0].roots.push(mask_root(0));
            assert_eq!(check_func_cert(&prog, i, t, &stray, &c).map_err(|e| e.why), Err(71), "fn {i} on {t:?}");
        }
    }
    assert!(checked > 0, "no framed function with StackMap rows");
}

#[test]
fn local_tail_calls_are_accepted() {
    let prog = tail_program();
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select(&prog, i, t);
            let v = linear_check(&prog, i, t, &mf, &no_mctx(&prog));
            match v {
                LinearVerdict::Accepted(st) if i != 2 => {
                    if i == 0 {
                        assert!(st.uses[super::table::form_index(super::table::Form::TailDirect)] == 1, "{t:?}");
                    }
                }
                LinearVerdict::Uncovered(_) if i == 2 => {}
                other => panic!("fn {i} on {t:?}: {other:?}\n{:#?}", mf.ops),
            }
        }
    }
}

#[test]
fn local_tail_call_mutants_are_rejected() {
    let prog = tail_program();
    for t in TARGETS {
        let mf = select(&prog, 0, t);
        // The wrong callee.
        let mut g = mf.clone();
        for op in g.ops.iter_mut() {
            if let MachOp::TailJmpFunc { func } = op {
                *func = 2;
            }
        }
        assert!(
            matches!(linear_check(&prog, 0, t, &g, &no_mctx(&prog)), LinearVerdict::Mismatch { why: "tail jump to the wrong function", .. }),
            "{t:?}"
        );
        // Each argument move dropped: the arguments are swapped, so every move matters.
        let mut dropped = 0;
        for j in 0..mf.ops.len() {
            if matches!(mf.ops[j], MachOp::MovRR { .. }) {
                let mut g = mf.clone();
                g.ops = mf.ops.iter().enumerate().filter(|(k, _)| *k != j).map(|(_, op)| op.clone()).collect();
                assert!(!linear_check(&prog, 0, t, &g, &no_mctx(&prog)).accepted(), "{t:?} without op {j}\n{:#?}", g.ops);
                dropped += 1;
            }
        }
        assert!(dropped > 0, "{t:?}: no argument move\n{:#?}", mf.ops);
        // A callee with match-context parameters is outside the table.
        let mut masks = no_mctx(&prog);
        masks[1] = 1;
        assert!(matches!(linear_check(&prog, 0, t, &mf, &masks), LinearVerdict::Uncovered(_)), "{t:?}");
        // The self loop jumping somewhere else than block 0's label.
        let ms = select(&prog, 2, t);
        let mut g = ms.clone();
        let extra = g.num_labels;
        g.num_labels += 1;
        for op in g.ops.iter_mut() {
            if let MachOp::Jmp { label: 0 } = op {
                *op = MachOp::Jmp { label: extra };
            }
        }
        g.ops.push(MachOp::Label(extra));
        g.ops.push(MachOp::Trap);
        assert!(!linear_check(&prog, 2, t, &g, &no_mctx(&prog)).accepted(), "{t:?}\n{:#?}", g.ops);
    }
}

/// A tail call with `n` arguments (all `ValId(0)`) to a function of `n` parameters that
/// returns its last.
fn wide_tail_program(n: u32) -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let ps: Vec<ValId> = (0..n).map(ValId).collect();
    let f0 = func(
        0,
        vec![ValId(0)],
        1,
        vec![block(
            0,
            vec![ValId(0)],
            vec![reds.clone()],
            SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(0); n as usize] },
        )],
    );
    let f1 = func(1, ps.clone(), n as usize, vec![block(0, ps, vec![reds], SsaTerm::Return(vec![ValId(n - 1)]))]);
    program_of(&[f0, f1])
}

/// Arguments beyond the argument registers go to the `ctx` x registers and then `x_extra`
/// (`mach.rs` `arg_loc`): a tail call and its callee with 9 (`ctx` x registers) and 30
/// (`x_extra` too on both targets) arguments are certified and the certificates check (30 on
/// x86-64; see below for AArch64); one more than `CTX_X_MAX_ARGS` is outside the table.
#[test]
fn tail_calls_through_the_x_registers_are_certified() {
    use crate::abi::CTX_X_MAX_ARGS;
    use crate::mach_verify::cert::check_func_cert;
    let mut mutated = 0;
    for n in [9, 30] {
        let prog = wide_tail_program(n);
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let v = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                assert!(v.accepted(), "n {n} fn {i} on {t:?}: {v:?}");
                let c = cert.expect("accepted without a certificate");
                let r = check_func_cert(&prog, i, t, &mf, &c).map_err(|e| e.why);
                if n > 24 && t != Target::LinuxX86_64 {
                    // On AArch64 a word moved memory to memory (an x register to a frame slot)
                    // goes through the emitter's scratch register x17, which `EncodedA64`
                    // keeps out of data ops (reason 66): not certified there yet.
                    assert!(r == Ok(()) || r == Err(66), "n {n} fn {i} on {t:?}: {r:?}");
                } else {
                    assert_eq!(r, Ok(()), "n {n} fn {i} on {t:?}");
                }
                // An `x_extra` access goes through the pointer loaded right before it: loading
                // that base from another `ctx` word instead is refused.
                let mut k = 0;
                while r == Ok(()) && k < mf.ops.len() {
                    if let MachOp::Load { dst, base, off } = mf.ops[k] {
                        if off == crate::abi::CTX_OFF_X_EXTRA {
                            let mut bad = mf.clone();
                            bad.ops[k] = MachOp::Load { dst, base, off: crate::abi::CTX_OFF_X_REGS };
                            assert!(check_func_cert(&prog, i, t, &bad, &c).is_err(), "n {n} fn {i} on {t:?} op {k}");
                            mutated += 1;
                        }
                    }
                    k += 1;
                }
            }
        }
    }
    assert!(mutated > 0, "{mutated}");
    let prog = wide_tail_program(CTX_X_MAX_ARGS as u32 + 1);
    for i in 0..2 {
        assert!(super::matcher::uncovered_reason(
            &prog.functions[i].ssa,
            &prog.atom_table,
            &prog.functions,
            &no_mctx(&prog)
        )
        .is_some());
    }
}

/// Every function `linear_check` accepts gets a certificate that `check_func_cert` accepts,
/// and the certified gate agrees with `linear_check`.
#[test]
fn certificates_of_accepted_functions_check() {
    use crate::mach_verify::cert::check_func_cert;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let v = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let w = super::linear_check_certified(&prog, i, t, &mf, &no_mctx(&prog));
                assert_eq!(v.accepted(), w.accepted(), "fn {i} on {t:?}: {v:?} / {w:?}");
                if v.accepted() {
                    let c = cert.expect("accepted without a certificate");
                    assert_eq!(check_func_cert(&prog, i, t, &mf, &c), Ok(()), "fn {i} on {t:?}");
                } else {
                    assert!(cert.is_none(), "fn {i} on {t:?}");
                }
            }
        }
    }
}

/// A Mach function of another module than its SSA function is refused (reason 59), whatever
/// its certificate.
#[test]
fn mach_function_of_another_module_is_rejected() {
    use crate::mach_verify::cert::check_func_cert;
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mut mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                tried += 1;
                mf.mod_atom = mf.mod_atom.wrapping_add(1);
                let r = check_func_cert(&prog, i, t, &mf, &c);
                assert_eq!(r.map_err(|e| e.why), Err(59), "fn {i} on {t:?}");
            }
        }
    }
    assert!(tried > 10, "{tried}");
}

/// The local checks after the rows: a dead `CallFunc; Ret` after the function's code breaks the
/// frame-depth table (61), a write to SP breaks `PINNED-SAFE` (62), `L: Jmp L` jumps to its own
/// address (63), and so does a `Jcc` back over labels only. Writes to ctx, the heap top and the
/// A64 link register, and `DivRem` / `FloatNeg`, are 62. Dead `Trap`s pass.
#[test]
fn local_check_mutants_are_rejected() {
    use crate::mach::MachOp;
    use crate::mach_verify::cert::{arch_of, check_func_cert};
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                tried += 1;
                let why = |m: &crate::mach::PhysMachFunction| check_func_cert(&prog, i, t, m, &c).map_err(|e| e.why);
                let mut traps = mf.clone();
                traps.ops.push(MachOp::Trap);
                traps.ops.push(MachOp::Trap);
                assert_eq!(why(&traps), Ok(()), "traps: fn {i} on {t:?}");
                let mut dead = mf.clone();
                dead.ops.push(MachOp::CallFunc { func: 0, safepoint: 0 });
                dead.ops.push(MachOp::Ret);
                assert_eq!(why(&dead), Err(61), "dead call: fn {i} on {t:?}");
                let a = arch_of(t);
                let mut pinned_writes = vec![
                    MachOp::MovRI { dst: a.sp, imm: 0 },
                    MachOp::MovRR { dst: a.ctx, src: 0 },
                    MachOp::AluRI { op: crate::mach::AluOp::Add, dst: a.heap, imm: 16 },
                    MachOp::DivRem { rem: false },
                    MachOp::FloatNeg { dst: 32, src: 33 },
                ];
                if a.ra != u8::MAX {
                    pinned_writes.push(MachOp::Load { dst: a.ra, base: a.sp, off: 0 });
                }
                for w in pinned_writes {
                    let mut m = mf.clone();
                    m.ops.push(w.clone());
                    m.ops.push(MachOp::Trap);
                    assert_eq!(why(&m), Err(62), "{w:?}: fn {i} on {t:?}");
                }
                let mut self_jmp = mf.clone();
                let l = self_jmp.num_labels;
                self_jmp.num_labels += 1;
                self_jmp.ops.push(MachOp::Label(l));
                self_jmp.ops.push(MachOp::Jmp { label: l });
                assert_eq!(why(&self_jmp), Err(63), "L: Jmp L: fn {i} on {t:?}");
                let mut self_jcc = mf.clone();
                let l = self_jcc.num_labels;
                self_jcc.num_labels += 1;
                self_jcc.ops.push(MachOp::Label(l));
                self_jcc.ops.push(MachOp::Label(l + 1));
                self_jcc.num_labels += 1;
                self_jcc.ops.push(MachOp::Jcc { cond: crate::mach::Cond::Eq, label: l });
                self_jcc.ops.push(MachOp::Trap);
                assert_eq!(why(&self_jcc), Err(63), "L: L': Jcc L: fn {i} on {t:?}");
            }
        }
    }
    assert!(tried > 10, "{tried}");
}

/// Every entry parameter is a `Term` (reason 67): retyping one entry parameter is refused.
#[test]
fn entry_param_type_mutants_are_rejected() {
    use crate::mach_verify::cert::check_func_cert;
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let p = match prog.functions[i].ssa.blocks[0].params.first() {
                    Some(p) => p.0 as usize,
                    None => continue,
                };
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                tried += 1;
                let mut retyped = prog.clone();
                retyped.functions[i].ssa.val_types[p] = crate::ssa::ValType::I64;
                assert_eq!(
                    check_func_cert(&retyped, i, t, &mf, &c).map_err(|e| e.why),
                    Err(67),
                    "fn {i} on {t:?}"
                );
            }
        }
    }
    assert!(tried > 0, "{tried}");
}

/// Off x86-64 the certified build takes no literal-pool address (reason 69): a `LeaSym` of a
/// literal is refused. On x86-64 reason 69 refuses it exactly when its literal is not admitted
/// (`lit_admitted`, a pointer literal of covered kinds).
#[test]
fn literal_lea_mutants_are_rejected() {
    use crate::mach::{MachOp, SymRef};
    use crate::mach_verify::cert::check_func_cert;
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                if check_func_cert(&prog, i, t, &mf, &c).is_err() {
                    continue;
                }
                tried += 1;
                let mut m = mf.clone();
                m.ops.push(MachOp::LeaSym { dst: 0, sym: SymRef::Literal(0) });
                m.ops.push(MachOp::Trap);
                let r = check_func_cert(&prog, i, t, &m, &c).map_err(|e| e.why);
                if crate::mach_verify::cert::is_x86_64(t) {
                    // Literal 0 is admitted (a pointer literal of covered kinds) or reason 69.
                    let admitted = crate::mach_verify::cert::lit_admitted(&prog.literals, &prog.atom_table, 0) == 0;
                    assert_eq!(r == Err(69), !admitted, "fn {i} on {t:?}: {r:?}");
                } else {
                    assert_eq!(r, Err(69), "fn {i} on {t:?}");
                }
            }
        }
    }
    assert!(tried > 0, "{tried}");
}

/// Every export naming a function has its entry block's arity (reason 68): an export of the
/// function with one more argument is refused.
#[test]
fn export_arity_mutants_are_rejected() {
    use crate::mach_verify::cert::check_func_cert;
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                if check_func_cert(&prog, i, t, &mf, &c).is_err() {
                    continue;
                }
                tried += 1;
                let f = &prog.functions[i].ssa;
                let n = f.blocks[0].params.len() as u32;
                let mut wrong = prog.clone();
                wrong.exports.push((f.mod_atom, f.fun_atom, n + 1, f.id));
                assert_eq!(
                    check_func_cert(&wrong, i, t, &mf, &c).map_err(|e| e.why),
                    Err(68),
                    "fn {i} on {t:?}"
                );
            }
        }
    }
    assert!(tried > 0, "{tried}");
}

/// The Mach function's parameter count is the entry block's, at most `CTX_X_MAX_ARGS`
/// (reason 64): one more parameter is refused, and so is a function with more parameters than
/// `CTX_X_MAX_ARGS`.
#[test]
fn parameter_count_mutants_are_rejected() {
    use crate::abi::CTX_X_MAX_ARGS;
    use crate::mach_verify::cert::check_func_cert;
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                tried += 1;
                let mut more = mf.clone();
                more.nparams += 1;
                assert_eq!(check_func_cert(&prog, i, t, &more, &c).map_err(|e| e.why), Err(64), "fn {i} on {t:?}");
                // A program whose function has more entry parameters than `CTX_X_MAX_ARGS`.
                let n = CTX_X_MAX_ARGS + 1;
                let mut wide = prog.clone();
                let entry = &mut wide.functions[i].ssa.blocks[0].params;
                while entry.len() < n {
                    let v = crate::ssa::ValId(100_000 + entry.len() as u32);
                    entry.push(v);
                }
                let mut wmf = mf.clone();
                wmf.nparams = n as u32;
                assert_eq!(check_func_cert(&wide, i, t, &wmf, &c).map_err(|e| e.why), Err(64), "fn {i} on {t:?}");
            }
        }
    }
    assert!(tried > 10, "{tried}");
}

/// The saved-CSR mask names only the target's CSRs, and none without a frame (reason 65); on
/// x86-64 every data op's registers are in the classes `emit_op` encodes (reason 66).
#[test]
fn csr_mask_and_register_class_mutants_are_rejected() {
    use crate::mach::{Cond, FloatBin, MachOp};
    use crate::mach_verify::cert::{arch_of, check_func_cert};
    let mut tried = 0;
    let mut frameless = 0;
    let mut tail_jumps = 0;
    let mut x86 = 0;
    let mut a64 = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                tried += 1;
                let a = arch_of(t);
                let why = |m: &crate::mach::PhysMachFunction| check_func_cert(&prog, i, t, m, &c).map_err(|e| e.why);
                if a.csrs.len() < 8 {
                    let mut wide = mf.clone();
                    wide.saved_csr_mask = mf.saved_csr_mask | (1u8 << a.csrs.len());
                    assert_eq!(why(&wide), Err(65), "mask beyond the CSRs: fn {i} on {t:?}");
                }
                if mf.frame_size == 0 {
                    frameless += 1;
                    let mut m = mf.clone();
                    m.saved_csr_mask = 1;
                    assert_eq!(why(&m), Err(65), "mask without a frame: fn {i} on {t:?}");
                }
                if !a.lr {
                    x86 += 1;
                    for op in [
                        MachOp::MovRI { dst: 16, imm: 0 },
                        MachOp::MovRR { dst: 0, src: 50 },
                        MachOp::PrimDesc { dst: 16, local: 0 },
                        MachOp::LeaSym { dst: 16, sym: crate::mach::SymRef::XRet },
                        MachOp::SetCC { cond: Cond::Unord, dst: 0 },
                        MachOp::LoadIdx { dst: 0, base: 1, index: 4, size: 8 },
                        MachOp::FloatBin { op: FloatBin::Sub, dst: 33, lhs: 34, rhs: 33 },
                        MachOp::FloatCmp { a: 0, b: 33 },
                    ] {
                        let mut m = mf.clone();
                        m.ops.push(op.clone());
                        m.ops.push(MachOp::Trap);
                        assert_eq!(why(&m), Err(66), "{op:?}: fn {i} on {t:?}");
                    }
                    // Indirect calls and tail jumps: the frame-depth table (reason 61) sees them
                    // first where the frame does not allow them; elsewhere 66 refuses r16.
                    for op in [
                        MachOp::CallInd { reg: 16, safepoint: 0 },
                        MachOp::TailJmpInd { reg: 16 },
                    ] {
                        let mut m = mf.clone();
                        m.ops.push(op.clone());
                        m.ops.push(MachOp::Trap);
                        let w = why(&m);
                        if w != Err(61) {
                            tail_jumps += 1;
                            assert_eq!(w, Err(66), "{op:?}: fn {i} on {t:?}");
                        }
                    }
                    let mut ok = mf.clone();
                    ok.ops.push(MachOp::FloatBin { op: FloatBin::Add, dst: 33, lhs: 34, rhs: 33 });
                    ok.ops.push(MachOp::Trap);
                    assert_eq!(why(&ok), Ok(()), "commuting FloatBin: fn {i} on {t:?}");
                } else {
                    a64 += 1;
                    for op in [
                        MachOp::MovRI { dst: 16, imm: 0 },
                        MachOp::MovRI { dst: 40, imm: 0 },
                        MachOp::MovRR { dst: 0, src: 31 },
                        MachOp::AluRR { op: crate::mach::AluOp::Add, dst: 17, src: 0 },
                        MachOp::Load { dst: 0, base: 16, off: 0 },
                        MachOp::SetCC { cond: Cond::Unord, dst: 0 },
                        MachOp::LoadIdx { dst: 0, base: 1, index: 31, size: 8 },
                        MachOp::FloatBin { op: FloatBin::Add, dst: 32, lhs: 33, rhs: 64 },
                        MachOp::FloatCmp { a: 0, b: 33 },
                        MachOp::IntToFloat { dst: 32, src: 33 },
                        MachOp::PrimDesc { dst: 40, local: 0 },
                        MachOp::PrimDesc { dst: 16, local: 0 },
                        MachOp::LeaSym { dst: 40, sym: crate::mach::SymRef::XRet },
                        MachOp::LeaSym { dst: 17, sym: crate::mach::SymRef::XRet },
                    ] {
                        let mut m = mf.clone();
                        m.ops.push(op.clone());
                        m.ops.push(MachOp::Trap);
                        assert_eq!(why(&m), Err(66), "{op:?}: fn {i} on {t:?}");
                    }
                    let mut ok = mf.clone();
                    ok.ops.push(MachOp::Load { dst: 0, base: 31, off: 0 });
                    ok.ops.push(MachOp::Trap);
                    assert_eq!(why(&ok), Ok(()), "SP base: fn {i} on {t:?}");
                }
            }
        }
    }
    assert!(
        tried > 10 && frameless > 0 && tail_jumps > 0 && x86 > 0 && a64 > 0,
        "{tried} {frameless} {tail_jumps} {x86} {a64}"
    );
}

/// The certificate is untrusted: a tampered one is refused.
#[test]
fn tampered_certificates_are_rejected() {
    use crate::mach_verify::cert::{check_func_cert, VLoc, NONE};
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let _ = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                let c = match cert {
                    Some(c) => c,
                    None => continue,
                };
                tried += 1;
                let bad = |d: &crate::mach_verify::cert::FuncCert, what: &str| {
                    assert!(check_func_cert(&prog, i, t, &mf, d).is_err(), "{what}: fn {i} on {t:?}");
                };
                // A missing row.
                let mut d = c.clone();
                d.rows.resize(d.rows.len() - 1, d.rows[0].clone());
                bad(&d, "missing row");
                // No boundary at the entry row.
                let mut d = c.clone();
                d.rows[0].op_at = NONE;
                bad(&d, "no entry boundary");
                // The entry row starting past the function's ops. (One op late can be right:
                // where the entry moves end and the first row's moves begin is not fixed.)
                let mut d = c.clone();
                d.rows[0].op_at = mf.ops.len() as u32 + 1;
                bad(&d, "entry past the ops");
                // A return point where the table has none.
                let mut d = c.clone();
                d.rows[0].ret_op_at = 0;
                bad(&d, "return point");
                // Every location of a value replaced by an immediate no op puts there.
                for r in 0..c.rows.len() {
                    if c.rows[r].loc.is_empty() {
                        continue;
                    }
                    let mut d = c.clone();
                    for e in d.rows[r].loc.iter_mut() {
                        e.loc = VLoc::Imm(0xdead_beef_0000_0003);
                    }
                    bad(&d, "forged locations");
                }
            }
        }
    }
    assert!(tried > 10, "{tried}");
}

/// The certified build's strict check decides on the small checker's verdict: the walk's own
/// certificate passes `certify` and `strict_result`, a tampered one is a `linear_check` error.
#[test]
fn strict_check_refuses_a_tampered_certificate() {
    use crate::mach_verify::cert::NONE;
    let mut tried = 0;
    for prog in [program(), tail_program()] {
        for t in TARGETS {
            for i in 0..prog.functions.len() {
                let mf = select(&prog, i, t);
                let mut cert = None;
                let v = super::linear_check_cert(&prog, i, t, &mf, &no_mctx(&prog), &mut cert);
                if !v.accepted() {
                    continue;
                }
                tried += 1;
                let ok = super::certify(&prog, i, t, &mf, v.clone(), &cert);
                assert!(super::strict_result(i, ok).is_ok(), "fn {i} on {t:?}");
                let mut bad = cert.clone().expect("accepted without a certificate");
                bad.rows[0].op_at = NONE;
                let w = super::certify(&prog, i, t, &mf, v.clone(), &Some(bad));
                assert!(!w.accepted(), "fn {i} on {t:?}: tampered certificate accepted");
                let e = super::strict_result(i, w).expect_err("tampered certificate passed the strict check");
                assert_eq!(e.stage, "linear_check", "fn {i} on {t:?}");
                assert!(super::strict_result(i, super::certify(&prog, i, t, &mf, v.clone(), &None)).is_err());
                // A function with a jump table is not certified, whatever its certificate
                // (MACHEV-JUMP-TABLE).
                let mut jt = mf.clone();
                jt.jump_tables.push(crate::mach::JumpTable::dense(0, alloc::vec![0]));
                let w = super::certify(&prog, i, t, &jt, v, &cert);
                assert!(!w.accepted(), "fn {i} on {t:?}: a function with a jump table accepted");
                assert!(super::strict_result(i, w).is_err());
            }
        }
    }
    assert!(tried > 10, "{tried}");
}

#[test]
fn push_u64_matches_display() {
    for n in [0u64, 7, 9, 10, 99, 100, 1234, 1_000_000, u64::MAX / 10, u64::MAX] {
        let mut s = alloc::string::String::new();
        crate::beam::reader::push_u64(&mut s, n);
        assert_eq!(s, alloc::format!("{n}"));
    }
}

/// `table::RT_ENTRIES` is exactly `MachEv.entryOf` in the Lean model, row by row: key, kind,
/// footprint, collects, ctx writes, suspends, may-exit, admitted (the certified build's column:
/// the rows of the ABI table do not read it; `EncodeVerify.Relocs.CertifiedRtName` reads it from the
/// extracted table, and `certifiedRtName_fourteen` lists the admitted rows).
#[test]
fn rt_entries_match_the_lean_table() {
    use super::table::*;
    use crate::abi_names::native_thunk::NativeThunk as T;
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../proofs/BeamcProofs/Sim/MachEv.lean"
    ));
    let start = text.find("def entryOf : Callee → Option RtEntry").expect("entryOf definition");
    let body = &text[start..];
    let body = &body[..body.find("\n\n").expect("end of entryOf")];
    let key = |k: &str| match k {
        ".rt .Yield" => T::Yield,
        ".rt .GcAlloc" => T::GcAlloc,
        ".rt .Raise" => T::Raise,
        ".thunk .bifDirect" => T::CallBifDirect,
        ".thunk .applyMfaPacked" => T::ApplyMfaPacked,
        ".grow" => T::GrowStack,
        ".rt .MakeFun" => T::MakeFun,
        ".rt .ApplyFun" => T::ApplyFun,
        ".rt .ApplyMfa" => T::ApplyMfa,
        ".rt .Send" => T::Send,
        ".rt .RecvPeek" => T::RecvPeek,
        ".thunk .recvNext" => T::RecvNext,
        ".rt .RecvRemove" => T::RecvRemove,
        ".rt .RecvWait" => T::RecvWait,
        ".rt .BifCmp" => T::BifCmp,
        ".rt .BifAdd" => T::BifAdd,
        ".rt .BifSub" => T::BifSub,
        ".rt .BifMul" => T::BifMul,
        ".rt .Prim" => T::Prim,
        ".rt .BsStartMatch" => T::BsStartMatch,
        ".rt .BsMatch" => T::BsMatch,
        other => panic!("unknown Lean key {other:?}"),
    };
    let kind = |k: &str| match k {
        ".oracleValue" => RtKind::OracleValue,
        ".oracleXRet" => RtKind::OracleXRet,
        ".specValue" => RtKind::SpecValue,
        ".specBool" => RtKind::SpecBool,
        ".specSign" => RtKind::SpecSign,
        ".resolver" => RtKind::Resolver,
        ".rtYield" => RtKind::RtYield,
        ".rtRaise" => RtKind::RtRaise,
        ".rtGcAlloc" => RtKind::RtGcAlloc,
        ".rtGrow" => RtKind::RtGrow,
        ".rtSend" => RtKind::RtSend,
        ".rtRecv" => RtKind::RtRecv,
        ".primDispatch" => RtKind::PrimDispatch,
        ".rtBs" => RtKind::RtBs,
        other => panic!("unknown Lean kind {other:?}"),
    };
    let footprint = |f: &str| match f {
        "0" => 0,
        "fpWorld" => FP_WORLD,
        "fpProcLocal" => FP_PROC_LOCAL,
        "fpMailbox" => FP_MAILBOX,
        "fpWorld ||| fpMailbox" => FP_WORLD | FP_MAILBOX,
        other => panic!("unknown Lean footprint {other:?}"),
    };
    let ctx = |c: &str| match c {
        "[]" => 0,
        "excFields" => CTX_EXC,
        "[.stackLimit, .savedSp]" => CTX_STACK_LIMIT | CTX_SAVED_SP,
        other => panic!("unknown Lean ctx writes {other:?}"),
    };
    let flag = |b: &str| match b {
        "true" => true,
        "false" => false,
        other => panic!("not a Bool {other:?}"),
    };
    // Rows: `some ⟨key, kind, footprint, collects, ctxWrites, suspends, mayExit, admitted⟩`, possibly
    // wrapped onto the next line.
    let flat: String = body.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut lean = Vec::new();
    for row in flat.split("some ⟨").skip(1) {
        let row = &row[..row.find('⟩').expect("row end")];
        // Split at top-level commas (the ctx list may contain commas).
        let mut fields = Vec::new();
        let (mut depth, mut from) = (0, 0);
        for (i, ch) in row.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => depth -= 1,
                ',' if depth == 0 => {
                    fields.push(row[from..i].trim());
                    from = i + 1;
                }
                _ => {}
            }
        }
        fields.push(row[from..].trim());
        assert_eq!(fields.len(), 8, "row {row:?}");
        lean.push(RtEntry {
            key: key(fields[0]),
            kind: kind(fields[1]),
            footprint: footprint(fields[2]),
            collects: flag(fields[3]),
            ctx_writes: ctx(fields[4]),
            suspends: flag(fields[5]),
            may_exit: flag(fields[6]),
            admitted: flag(fields[7]),
            fetch_local: true,
            args: 0,
            results: 0,
            result: RtResult::Own,
            writes_heap: false,
            fail_sentinel: None,
            barrier: 0,
        });
    }
    // Every Lean row is the Rust row of its key on the columns `MachEv` reads (not the
    // calling-convention columns, which only the producer reads); a Rust row with no Lean row (no
    // `MachEv` semantics yet) is not admitted.
    let lean_cols = |e: &RtEntry| (e.key, e.kind, e.footprint, e.collects, e.ctx_writes, e.suspends, e.may_exit, e.admitted);
    for l in lean.iter() {
        let e = RT_ENTRIES.iter().find(|e| e.key == l.key).unwrap_or_else(|| panic!("{:?} not in Rust", l.key));
        assert_eq!(lean_cols(e), lean_cols(l), "row {:?}", e.key);
    }
    for e in RT_ENTRIES.iter() {
        if !lean.iter().any(|l| l.key == e.key) {
            assert!(!e.admitted, "{:?} admitted without a MachEv row", e.key);
        }
    }
}

/// The table's own invariants (v2.1): keys are distinct; every footprint is within the certified
/// one; a `Spec` kind does not suspend; an admitted row is one the certified templates call
/// (today exactly `Yield`, `Raise`, `CallBifDirect`, `ApplyMfaPacked`, `GrowStack`) or one only
/// the cut route accepts (`GcAlloc`, `MakeFun`, `Prim`, `ApplyMfa`, `BifCmp`, `BifAdd`, `BifSub`, `Send`).
#[test]
fn rt_entries_invariants() {
    use super::table::*;
    use crate::abi_names::native_thunk::NativeThunk as T;
    for (i, e) in RT_ENTRIES.iter().enumerate() {
        if e.admitted {
            assert_eq!(e.footprint & CERTIFIED_FOOTPRINT, e.footprint, "{:?}", e.key);
        }
        if e.key != T::BifMul {
            assert!(!(e.kind.is_spec() && e.suspends), "{:?}", e.key);
        }
        // Calling-convention columns: an `Own` row carries none; a producer row names its
        // barrier, does not suspend (except `BifMul`, which traps with `Y_YIELD` and resumes
        // in place under `blocking_thunk!`), and has at least the x-register count argument.
        if e.result == RtResult::Own {
            assert_eq!((e.args, e.results, e.barrier, e.fail_sentinel), (0, 0, 0, None), "{:?}", e.key);
        } else {
            assert!(e.barrier != 0 && (!e.suspends || e.key == T::BifMul) && e.args >= 1 && e.results == 1, "{:?}", e.key);
        }
        for f in &RT_ENTRIES[i + 1..] {
            assert_ne!(e.key, f.key);
        }
    }
    // FETCH-LOCAL is a property of builtin requests, not of thunk rows (Front C, 12-16): `Yield`
    // is the row that fetches signals, so it says false.
    assert!(!RT_ENTRIES.iter().find(|e| e.key == T::Yield).unwrap().fetch_local);
    // The builtin rows: every admitted builtin is fetch-local and within the certified footprint
    // (v2.1 §4; Front C's FETCH-LOCAL), one that may suspend depends on its arguments alone, and a
    // call's collect / suspend is the thunk's or the builtin's. The thunks suspend nothing themselves.
    let packed = RT_ENTRIES.iter().find(|e| e.key == T::ApplyMfaPacked).copied().unwrap();
    let direct = RT_ENTRIES.iter().find(|e| e.key == T::CallBifDirect).copied().unwrap();
    for b in ADMITTED.iter() {
        assert!(!b.suspends || b.footprint == 0, "{}:{}/{} suspends and has a footprint", b.module, b.function, b.arity);
        assert!(b.fetch_local, "{}:{}/{} not fetch-local", b.module, b.function, b.arity);
        assert_eq!(b.footprint & CERTIFIED_FOOTPRINT, b.footprint);
        assert_eq!(call_collects(packed, *b), packed.collects || b.collects);
        assert_eq!(call_suspends(packed, *b), b.suspends);
        assert_eq!(call_collects(direct, *b), direct.collects || b.collects);
        assert_eq!(call_suspends(direct, *b), b.suspends);
    }
    // `Runtime.Sync`-admitted rows (`fetch_local: false`): strictly disjoint from `ADMITTED`,
    // non-suspending, and within the certified footprint.
    for b in SYNC_ADMITTED.iter() {
        assert!(!b.fetch_local, "{}:{}/{} in SYNC_ADMITTED has fetch_local = true", b.module, b.function, b.arity);
        assert!(!b.suspends, "{}:{}/{} in SYNC_ADMITTED suspends", b.module, b.function, b.arity);
        assert!(!f0_builtin(b.module, b.function, b.arity), "{}:{}/{} in both ADMITTED and SYNC_ADMITTED", b.module, b.function, b.arity);
        assert_eq!(b.footprint & CERTIFIED_FOOTPRINT, b.footprint);
        assert_eq!(call_collects(packed, *b), packed.collects || b.collects);
        assert_eq!(call_suspends(packed, *b), false);
        assert_eq!(call_collects(direct, *b), direct.collects || b.collects);
        assert_eq!(call_suspends(direct, *b), false);
    }
    let suspending: Vec<_> = ADMITTED.iter().filter(|b| b.suspends).map(|b| (b.module, b.function, b.arity)).collect();
    let yields = [
        ("erlang", "++", 2),
        ("lists", "member", 2),
        ("lists", "reverse", 2),
        ("lists", "keyfind", 3),
        ("erlang", "length", 1),
        ("erlang", "integer_to_list", 1),
        ("erlang", "--", 2),
        ("erlang", "bsl", 2),
        ("erlang", "bsr", 2),
        ("erlang", "div", 2),
        ("maps", "merge", 2),
        ("lists", "keymember", 3),
        ("erlang", "binary_to_list", 1),
        ("erlang", "list_to_binary", 1),
        ("erlang", "rem", 2),
        ("erlang", "iolist_to_binary", 1),
        ("erlang", "integer_to_list", 2),
        ("maps", "keys", 1),
        ("maps", "from_list", 1),
        ("lists", "keysearch", 3),
        ("erlang", "*", 2),
        ("erlang", "integer_to_binary", 1),
        ("erlang", "integer_to_binary", 2),
        ("erlang", "iolist_size", 1),
        ("erlang", "iolist_to_iovec", 1),
        ("binary", "list_to_bin", 1),
        ("erlang", "binary_to_list", 3),
        ("erlang", "bitstring_to_list", 1),
        ("maps", "values", 1),
        ("erlang", "md5", 1),
        ("erlang", "crc32", 1),
        ("erlang", "crc32", 2),
        ("erlang", "adler32", 1),
        ("erlang", "adler32", 2),
        ("erlang", "tuple_to_list", 1),
        ("maps", "from_keys", 2),
        ("erlang", "make_tuple", 2),
        ("erlang", "make_tuple", 3),
        ("binary", "copy", 1),
        ("binary", "copy", 2),
        ("erlang", "phash2", 1),
        ("erlang", "phash2", 2),
        ("erlang", "phash", 2),
        ("erlang", "external_size", 1),
        ("erlang", "external_size", 2),
        ("binary", "split", 2),
        ("binary", "split", 3),
        ("binary", "match", 2),
        ("binary", "match", 3),
        ("binary", "matches", 2),
        ("binary", "matches", 3),
        ("ets", "match_spec_run_r", 3),
        ("erlang", "term_to_binary", 1),
        ("erlang", "term_to_binary", 2),
        ("erlang", "term_to_iovec", 1),
        ("erlang", "term_to_iovec", 2),
        ("re", "run", 3),
        ("re", "run", 2),
    ];
    assert_eq!(suspending, yields);
    let admitted: Vec<_> = RT_ENTRIES.iter().filter(|e| e.admitted).map(|e| e.key).collect();
    assert_eq!(admitted, [T::Yield, T::GcAlloc, T::Raise, T::CallBifDirect, T::ApplyMfaPacked, T::GrowStack, T::MakeFun, T::ApplyFun, T::Prim, T::Send, T::ApplyMfa, T::BifCmp, T::BifAdd, T::BifSub, T::BifMul]);
}

/// Pointer literals (`ConstLiteral`, `LeaSym d (Literal n)`): literal arena 0 `ok`, 1 `1`,
/// 2 `{ok, 1}`, 3 `#{ok => 1}`, 4 `fun m:f/0`, 5 `{#{ok => 1}, 1}`, 6 a native record. Function
/// `i` returns literal `LITS[i]`; the last returns the immediate `1` through `ConstLiteral`.
const LITS: [u32; 6] = [2, 3, 4, 5, 6, 1];

fn literal_program() -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let mut functions = Vec::new();
    for (i, lit) in LITS.iter().enumerate() {
        let f = func(
            i as u32,
            vec![],
            1,
            vec![block(0, vec![], vec![reds.clone(), SsaInstr::ConstLiteral { dst: ValId(0), lit: *lit }], SsaTerm::Return(vec![ValId(0)]))],
        );
        functions.push(lower_function(&f).expect("lower literal function"));
    }
    LowProgram {
        atom_table: atoms(),
        functions,
        exports: vec![],
        literals: vec![
            LitNode::Atom(6),
            LitNode::Small(1),
            LitNode::Tuple(vec![0, 1]),
            LitNode::Map { keys: vec![0], values: vec![1] },
            LitNode::ExternalFun { mod_atom: 6, fun_atom: 6, arity: 0 },
            LitNode::Tuple(vec![3, 1]),
            LitNode::NativeRecord { mod_atom: 6, name_atom: 6, exported: false, field_atoms: vec![], values: vec![] },
        ],
        on_load: vec![],
        records: vec![],
    }
}

#[test]
fn pointer_literals_are_walked() {
    use super::table::{form_index, Form};
    let prog = literal_program();
    let mut admitted = 0;
    for t in TARGETS {
        for i in 0..5 {
            let mf = select(&prog, i, t);
            assert!(mf.ops.iter().any(|op| matches!(op, MachOp::LeaSym { sym: crate::mach::SymRef::Literal(_), .. })), "{i} {t:?}: {:#?}", mf.ops);
            match linear_check(&prog, i, t, &mf, &no_mctx(&prog)) {
                LinearVerdict::Accepted(st) => assert_eq!(st.uses[form_index(Form::ConstLit)], 1, "{i} {t:?}"),
                other => panic!("{i} {t:?}: {other:?}\n{:#?}", mf.ops),
            }
            // On x86-64 (the headline's target) the certified build admits a pointer literal of a
            // covered kind and refuses the others by kind (`lit_row`); elsewhere it still refuses
            // every literal address (reason 69).
            let c = super::linear_check_certified(&prog, i, t, &mf, &no_mctx(&prog));
            if crate::mach_verify::cert::is_x86_64(t) {
                let by_kind = matches!(c, LinearVerdict::Mismatch { why, .. } if why == "literal address" || (why.starts_with("const_lit: a") && why.ends_with("reachable from the literal")));
                assert!(c.accepted() || by_kind, "{i} {t:?}: {c:?}");
                if c.accepted() {
                    admitted += 1;
                }
            } else {
                assert!(matches!(c, LinearVerdict::Mismatch { why: "literal address", .. }), "{i} {t:?}: {c:?}");
            }
        }
        // 5: an immediate through `ConstLiteral` has no `LeaSym`: outside the form (uncovered).
        let mf = select(&prog, 5, t);
        assert!(!linear_check(&prog, 5, t, &mf, &no_mctx(&prog)).accepted(), "immediate {t:?}");
    }
    assert!(admitted > 0, "no covered pointer literal admitted on x86-64");
}

#[test]
fn pointer_literal_mutants_are_rejected() {
    let prog = literal_program();
    for t in TARGETS {
        let mf = select(&prog, 0, t);
        // Another literal's address (a covered one: the walk's literal check, not the kinds).
        let mut g = mf.clone();
        for op in g.ops.iter_mut() {
            if let MachOp::LeaSym { sym: crate::mach::SymRef::Literal(n), .. } = op {
                *n = 0;
            }
        }
        assert!(!linear_check(&prog, 0, t, &g, &no_mctx(&prog)).accepted(), "other literal {t:?}");
        // The address into a register the return does not read.
        let mut g = mf.clone();
        for op in g.ops.iter_mut() {
            if let MachOp::LeaSym { dst, sym: crate::mach::SymRef::Literal(_) } = op {
                *dst = crate::mach::reg_info(t).s1;
            }
        }
        assert!(!linear_check(&prog, 0, t, &g, &no_mctx(&prog)).accepted(), "dst {t:?}");
    }
}

/// `abi_names::BOOT_EXPORT_FIRST` is exactly the Lean `bootExportFirst` list, row by row
/// (`Spec/F0Builtins.lean`, where `bootExportFirst_not_f0Builtin` keeps it apart from the builtins).
#[test]
fn boot_export_first_matches_the_lean_list() {
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../proofs/BeamcProofs/Spec/F0Builtins.lean"
    ));
    let start = text.find("def bootExportFirst").expect("bootExportFirst definition");
    let body = &text[start..];
    let open = body.find('[').expect("list start");
    let close = body.find(']').expect("list end");
    let list = &body[open + 1..close];
    let mut lean: Vec<(String, String, u8)> = Vec::new();
    for tuple in list.split(')') {
        let t = tuple.trim().trim_start_matches(',').trim().trim_start_matches('(');
        if t.is_empty() {
            continue;
        }
        let parts: Vec<&str> = t.split(',').map(|p| p.trim()).collect();
        assert_eq!(parts.len(), 3, "tuple {t:?}");
        lean.push((
            parts[0].trim_matches('"').into(),
            parts[1].trim_matches('"').into(),
            parts[2].parse().expect("arity"),
        ));
    }
    assert_eq!(list.matches("(\"").count(), lean.len(), "unparsed tuples in bootExportFirst");
    let rust = crate::abi_names::BOOT_EXPORT_FIRST;
    assert_eq!(lean.len(), rust.len(), "{lean:?} vs {rust:?}");
    for (i, (m, f, a)) in lean.iter().enumerate() {
        assert_eq!((m.as_str(), f.as_str(), *a), rust[i], "entry {i}");
    }
}

/// `ConsHead` / `ConsTail` of a parameter: `hd(L)`, `tl(L)`, and both (`[hd(L) | ...]` read twice).
fn cons_program() -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let l = ValId(0);
    let shapes: Vec<(Vec<SsaInstr>, ValId, usize)> = vec![
        (vec![reds.clone(), SsaInstr::ConsHead { dst: ValId(1), list: l }], ValId(1), 2),
        (vec![reds.clone(), SsaInstr::ConsTail { dst: ValId(1), list: l }], ValId(1), 2),
        (
            vec![
                reds.clone(),
                SsaInstr::ConsTail { dst: ValId(1), list: l },
                SsaInstr::ConsHead { dst: ValId(2), list: ValId(1) },
            ],
            ValId(2),
            3,
        ),
    ];
    let mut functions = Vec::new();
    for (i, (instrs, ret, n)) in shapes.into_iter().enumerate() {
        let f = func(i as u32, vec![l], n, vec![block(0, vec![l], instrs, SsaTerm::Return(vec![ret]))]);
        functions.push(lower_function(&f).expect("lower cons function"));
    }
    LowProgram { atom_table: atoms(), functions, exports: vec![], literals: vec![], on_load: vec![], records: vec![] }
}

#[test]
fn cons_cells_are_read() {
    use super::table::{form_index, Form};
    let prog = cons_program();
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select(&prog, i, t);
            assert!(mf.ops.iter().any(|op| matches!(op, MachOp::Load { .. })), "{i} {t:?}: {:#?}", mf.ops);
            match linear_check(&prog, i, t, &mf, &no_mctx(&prog)) {
                LinearVerdict::Accepted(st) => assert!(st.uses[form_index(Form::ConsGet)] >= 1, "{i} {t:?}"),
                other => panic!("{i} {t:?}: {other:?}\n{:#?}", mf.ops),
            }
            let c = super::linear_check_certified(&prog, i, t, &mf, &no_mctx(&prog));
            assert!(c.accepted(), "{i} {t:?}: {c:?}");
        }
    }
}

#[test]
fn cons_load_mutants_are_rejected() {
    let prog = cons_program();
    let mut tried = 0;
    for t in TARGETS {
        let mf = select(&prog, 0, t);
        let k = mf.ops.iter().position(|op| matches!(op, MachOp::Load { .. })).expect("the cons load");
        // the tail's offset for the head; another base register
        let mut a = mf.clone();
        if let MachOp::Load { off, .. } = &mut a.ops[k] {
            *off += 8;
        }
        assert!(!super::linear_check_certified(&prog, 0, t, &a, &no_mctx(&prog)).accepted(), "offset {t:?}");
        let mut b = mf.clone();
        if let MachOp::Load { base, .. } = &mut b.ops[k] {
            *base = if *base == 0 { 1 } else { 0 };
        }
        assert!(!super::linear_check_certified(&prog, 0, t, &b, &no_mctx(&prog)).accepted(), "base {t:?}");
        tried += 1;
    }
    assert!(tried > 0);
}

fn case(key: SwitchKey, target: u32, args: Vec<ValId>) -> SwitchCase {
    SwitchCase { key, target: BlockId(target), args }
}

fn atom_block(id: u32, dst: u32, atom_id: u32) -> SsaBlock {
    block(id, vec![], vec![SsaInstr::ConstAtom { dst: ValId(dst), atom_id }], SsaTerm::Return(vec![ValId(dst)]))
}

/// Switches on parameter 0: two atoms; seven keys, atoms and integers, unsorted, two to one block;
/// edges with arguments (moves on the edges, and one block taken from two edges); a repeated key;
/// a value that lives across the switch; one case.
fn switch_program(kind: SwitchKind) -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let (a, s) = (SwitchKey::Atom, SwitchKey::Small);
    let (x, y) = (ValId(0), ValId(1));
    let sw = |cases: Vec<SwitchCase>, default: u32, default_args: Vec<ValId>| SsaTerm::Switch {
        val: x,
        kind,
        cases,
        default: BlockId(default),
        default_args,
    };
    let entry = |ps: Vec<ValId>, t: SsaTerm| block(0, ps, vec![reds.clone()], t);
    let keys = |ks: Vec<SwitchKey>| if kind == SwitchKind::Exact { ks } else { (0..ks.len() as i64).map(s).collect() };
    let k2 = keys(vec![a(6), a(7)]);
    let k7 = keys(vec![a(6), s(-3), a(2), s(900), a(5), s(0), a(1)]);
    let fs = [
        func(0, vec![x], 3, vec![
            entry(vec![x], sw(vec![case(k2[0], 2, vec![]), case(k2[1], 1, vec![])], 3, vec![])),
            atom_block(1, 1, 6),
            atom_block(2, 2, 7),
            block(3, vec![], vec![], SsaTerm::Return(vec![x])),
        ]),
        func(1, vec![x], 4, vec![
            entry(vec![x], sw(
                vec![
                    case(k7[0], 1, vec![]), case(k7[1], 2, vec![]), case(k7[2], 1, vec![]), case(k7[3], 3, vec![]),
                    case(k7[4], 2, vec![]), case(k7[5], 3, vec![]), case(k7[6], 1, vec![]),
                ], 4, vec![])),
            atom_block(1, 1, 6),
            atom_block(2, 2, 7),
            atom_block(3, 3, 5),
            block(4, vec![], vec![], SsaTerm::Return(vec![x])),
        ]),
        func(2, vec![x, y], 4, vec![
            entry(vec![x, y], sw(
                vec![case(k2[0], 1, vec![y, x]), case(k2[1], 1, vec![x, y])], 2, vec![])),
            block(1, vec![ValId(2), ValId(3)], vec![], SsaTerm::TailCallBif { mod_atom: 1, fun_atom: 2, args: vec![ValId(2), ValId(3)] }),
            block(2, vec![], vec![], SsaTerm::Return(vec![y])),
        ]),
        func(3, vec![x], 4, vec![
            entry(vec![x], sw(
                vec![case(k2[0], 1, vec![]), case(if kind == SwitchKind::Exact { k2[0] } else { k2[1] }, 2, vec![]), case(s(4), 3, vec![])], 3, vec![])),
            atom_block(1, 1, 6),
            atom_block(2, 2, 7),
            atom_block(3, 3, 5),
        ]),
        func(4, vec![x, y], 5, vec![
            entry(vec![x, y], sw(vec![case(k2[0], 1, vec![y]), case(k2[1], 2, vec![])], 1, vec![x])),
            block(1, vec![ValId(2)], vec![reds.clone()], SsaTerm::Return(vec![ValId(2)])),
            block(2, vec![], vec![], SsaTerm::Return(vec![y])),
        ]),
        func(5, vec![x], 2, vec![
            entry(vec![x], sw(vec![case(k2[0], 1, vec![])], 2, vec![])),
            atom_block(1, 1, 7),
            block(2, vec![], vec![], SsaTerm::Return(vec![x])),
        ]),
    ];
    let functions = fs.iter().map(|f| lower_function(f).expect("lower switch function")).collect();
    LowProgram { atom_table: atoms(), functions, exports: vec![], literals: vec![], on_load: vec![], records: vec![] }
}

/// Selected as the certified build does: no jump or value tables.
fn select_certified(prog: &LowProgram, i: usize, t: Target) -> PhysMachFunction {
    let nothrow = vec![false; prog.functions.len()];
    crate::mach::select_function_mode(prog, i, t, &[], &nothrow, false, 0, true).expect("select")
}

/// The comparisons of the selector: (op index of the `CmpRI`, its immediate).
fn key_compares(mf: &PhysMachFunction) -> Vec<(usize, i32)> {
    let mut out = Vec::new();
    for k in 1..mf.ops.len() {
        if let (MachOp::CmpRI { imm, .. }, MachOp::Jcc { cond, .. }) = (&mf.ops[k - 1], &mf.ops[k]) {
            // (no key's word is 0: `CmpRI CRET, 0` is a tail call's)
            if matches!(cond, crate::mach::Cond::Eq | crate::mach::Cond::Ne) && *imm != 0 {
                out.push((k - 1, *imm));
            }
        }
    }
    out
}

#[test]
fn switches_are_walked() {
    use super::table::{form_index, Form};
    let prog = switch_program(SwitchKind::Exact);
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select_certified(&prog, i, t);
            match linear_check(&prog, i, t, &mf, &no_mctx(&prog)) {
                LinearVerdict::Accepted(st) => assert!(st.uses[form_index(Form::Switch)] >= 1, "{i} {t:?}"),
                other => panic!("{i} {t:?}: {other:?}\n{:#?}", mf.ops),
            }
            let c = super::linear_check_certified(&prog, i, t, &mf, &no_mctx(&prog));
            assert!(c.accepted(), "{i} {t:?}: {c:?}\n{:#?}", mf.ops);
        }
    }
}

/// The reason `check_func_cert` gives for `mf` with the certificate of the selected function.
fn switch_why(prog: &LowProgram, i: usize, t: Target, good: &PhysMachFunction, mf: &PhysMachFunction) -> Result<(), u16> {
    let mut cert = None;
    let v = super::linear_check_cert(prog, i, t, good, &no_mctx(prog), &mut cert);
    assert!(v.accepted(), "{i} {t:?}: {v:?}");
    crate::mach_verify::cert::check_func_cert(prog, i, t, mf, &cert.unwrap()).map_err(|e| e.why)
}

#[test]
fn switch_mutants_are_rejected() {
    let prog = switch_program(SwitchKind::Exact);
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select_certified(&prog, i, t);
            let cmps = key_compares(&mf);
            assert!(!cmps.is_empty(), "{i} {t:?}");
            for (n, (k, imm)) in cmps.iter().enumerate() {
                let refused = |what: &str, m: &PhysMachFunction, first: u16| {
                    let direct = super::linear_check_certified(&prog, i, t, m, &no_mctx(&prog));
                    assert!(!direct.accepted(), "{what} {n}: {i} {t:?}\n{:#?}", m.ops);
                    let why = switch_why(&prog, i, t, &mf, m);
                    // The first comparison also names the selector's register.
                    assert!(why == Err(95) || why == Err(first), "{what} {n}: {i} {t:?}: {why:?}");
                };
                // another key; another register; a branch on another condition; no comparison
                let mut a = mf.clone();
                if let MachOp::CmpRI { imm: x, .. } = &mut a.ops[*k] {
                    *x = imm + 64;
                }
                refused("key", &a, 95);
                let mut b = mf.clone();
                if let MachOp::CmpRI { a: r, .. } = &mut b.ops[*k] {
                    *r = if *r == 1 { 2 } else { 1 };
                }
                refused("register", &b, 93);
                let mut c = mf.clone();
                if let MachOp::Jcc { cond, .. } = &mut c.ops[k + 1] {
                    *cond = crate::mach::Cond::Le;
                }
                refused("condition", &c, 95);
                let mut d = mf.clone();
                d.ops[*k] = MachOp::MovRI { dst: 2, imm: 0 };
                refused("no comparison", &d, 93);
                // the two sides exchanged: an edge to the wrong block, or the chain lost (the last key
                // of function 3 goes where the default goes: exchanging its sides changes nothing)
                if i == 3 && n + 1 == cmps.len() {
                    continue;
                }
                let mut e = mf.clone();
                if let MachOp::Jcc { cond, .. } = &mut e.ops[k + 1] {
                    *cond = negate_cond(*cond);
                }
                assert!(!super::linear_check_certified(&prog, i, t, &e, &no_mctx(&prog)).accepted(), "sides {n}: {i} {t:?}");
                assert!(switch_why(&prog, i, t, &mf, &e).is_err(), "sides {n}: {i} {t:?}");
            }
        }
        // Function 1: the first case's branch taken to the second case's block.
        let mf = select_certified(&prog, 1, t);
        let cmps = key_compares(&mf);
        let mut m = mf.clone();
        m.ops[cmps[0].0 + 1] = mf.ops[cmps[1].0 + 1].clone();
        assert!(!super::linear_check_certified(&prog, 1, t, &m, &no_mctx(&prog)).accepted(), "target {t:?}");
        assert_eq!(switch_why(&prog, 1, t, &mf, &m), Err(14), "target {t:?}");
        // Two cases compared in the other order: refused (the chain is the source's order).
        let mut m = mf.clone();
        m.ops.swap(cmps[0].0, cmps[1].0);
        m.ops.swap(cmps[0].0 + 1, cmps[1].0 + 1);
        assert_eq!(switch_why(&prog, 1, t, &mf, &m), Err(95), "order {t:?}");
    }
}

/// An edge's moves are checked: a register that an edge of function 2 or 4 leaves with another
/// argument is a refused location.
#[test]
fn switch_edge_move_mutants_are_rejected() {
    let prog = switch_program(SwitchKind::Exact);
    let mut tried = 0;
    for t in TARGETS {
        for i in [2usize, 4] {
            let mf = select_certified(&prog, i, t);
            let last = key_compares(&mf).last().expect("a comparison").0;
            for k in last + 2..mf.ops.len() {
                let MachOp::MovRR { dst, src } = mf.ops[k] else { continue };
                if dead_write(&mf.ops, k, t) || dst == src {
                    continue;
                }
                let mut m = mf.clone();
                m.ops[k] = MachOp::MovRI { dst, imm: 0 };
                assert!(!super::linear_check_certified(&prog, i, t, &m, &no_mctx(&prog)).accepted(), "op {k}: {i} {t:?}\n{:#?}", mf.ops);
                tried += 1;
            }
        }
    }
    assert!(tried > 0);
}

/// Switches whose arms end alike, so the selected code shares their tails: two blocks that return the
/// same value, one of them entered twice (its own label is gone); an arm that a tail call ends after
/// a value stayed where its edge left it.
fn shared_tail_program() -> LowProgram {
    let reds = SsaInstr::RedsCheck { cost: 1 };
    let (x, y, z) = (ValId(0), ValId(1), ValId(2));
    let ps = vec![x, y, z];
    let key = SwitchKey::Atom;
    let sw = |cases: Vec<SwitchCase>, default: u32| SsaTerm::Switch {
        val: x,
        kind: SwitchKind::Exact,
        cases,
        default: BlockId(default),
        default_args: vec![],
    };
    let ret = |id: u32, v: ValId| block(id, vec![], vec![], SsaTerm::Return(vec![v]));
    let call = |id: u32, callee: u32, args: Vec<ValId>| block(id, vec![], vec![], SsaTerm::TailCallDirect { callee: FuncId(callee), args });
    let entry = |t: SsaTerm| block(0, ps.clone(), vec![reds.clone()], t);
    let c = |a: u32, b: u32| case(key(a), b, vec![]);
    program_of(&[
        func(0, ps.clone(), 3, vec![entry(sw(vec![c(6, 1), c(7, 2), c(5, 1)], 3)), ret(1, y), ret(2, y), ret(3, z)]),
        func(1, ps.clone(), 3, vec![
            entry(sw(vec![c(6, 1), c(7, 2), c(5, 3)], 4)),
            call(1, 2, vec![z, y, x]),
            call(2, 2, vec![z, y, x]),
            ret(3, y),
            ret(4, y),
        ]),
        func(2, ps.clone(), 3, vec![entry(sw(vec![c(6, 1), c(7, 2)], 2)), ret(1, z), call(2, 0, vec![y, z, x])]),
    ])
}

/// Shared tails are walked, on every path that comes to them: a move whose result is used cannot be
/// changed.
#[test]
fn shared_tails_are_walked() {
    let prog = shared_tail_program();
    let (mut merged, mut tried) = (0, 0);
    for t in TARGETS {
        for i in 0..prog.functions.len() {
            let mf = select_certified(&prog, i, t);
            let v = super::linear_check_certified(&prog, i, t, &mf, &no_mctx(&prog));
            assert!(v.accepted(), "{i} {t:?}: {v:?}\n{:#?}", mf.ops);
            let blocks = prog.functions[i].ssa.blocks.len() as u32;
            merged += (1..blocks).filter(|b| !mf.ops.contains(&MachOp::Label(*b))).count();
            for k in 0..mf.ops.len() {
                let MachOp::MovRR { dst, src } = mf.ops[k] else { continue };
                if dead_write(&mf.ops, k, t) || dst == src {
                    continue;
                }
                let mut m = mf.clone();
                m.ops[k] = MachOp::MovRI { dst, imm: 0 };
                assert!(!super::linear_check_certified(&prog, i, t, &m, &no_mctx(&prog)).accepted(), "op {k}: {i} {t:?}\n{:#?}", mf.ops);
                // (the argument of the cold `Yield` call is the matcher's to check, not the certificate's)
                if !matches!(mf.ops.get(k + 1), Some(MachOp::CallRt { .. })) {
                    assert!(switch_why(&prog, i, t, &mf, &m).is_err(), "op {k}: {i} {t:?}\n{:#?}", mf.ops);
                    tried += 1;
                }
            }
        }
    }
    assert!(merged > 0 && tried > 0, "{merged} {tried}");
}

/// `SwitchKind::TupleArity` is refused by the matcher and, whatever certificate it is given, by the
/// certificate checker: the word compared is a header's, of a value nothing shows is a tuple.
#[test]
fn tuple_arity_switches_are_refused() {
    let exact = switch_program(SwitchKind::Exact);
    let tuple = switch_program(SwitchKind::TupleArity);
    for t in TARGETS {
        for i in 0..tuple.functions.len() {
            let mf = select_certified(&tuple, i, t);
            let v = linear_check(&tuple, i, t, &mf, &no_mctx(&tuple));
            assert_eq!(v, LinearVerdict::Uncovered("Switch(TupleArity)"), "{i} {t:?}");
            // The exact switch's ops and certificate against the same switch read as an arity one.
            let good = select_certified(&exact, i, t);
            let mut cert = None;
            assert!(super::linear_check_cert(&exact, i, t, &good, &no_mctx(&exact), &mut cert).accepted());
            let mut arity = exact.clone();
            for b in &mut arity.functions[i].ssa.blocks {
                if let SsaTerm::Switch { kind, .. } = &mut b.term {
                    *kind = SwitchKind::TupleArity;
                }
            }
            let r = crate::mach_verify::cert::check_func_cert(&arity, i, t, &good, &cert.unwrap());
            assert_eq!(r.map_err(|e| e.why), Err(92), "{i} {t:?}");
        }
    }
}

/// An exact switch outside the rule: no case, a key too wide for `CmpRI`, a selector that is no
/// `Term`. The matcher names it uncovered; the certificate checker refuses it whatever it is given.
#[test]
fn switches_outside_the_rule_are_refused() {
    let good_prog = switch_program(SwitchKind::Exact);
    for t in TARGETS {
        let good = select_certified(&good_prog, 0, t);
        let mut cert = None;
        assert!(super::linear_check_cert(&good_prog, 0, t, &good, &no_mctx(&good_prog), &mut cert).accepted());
        let cert = cert.unwrap();
        for (what, why) in [("no case", 92), ("selector", 47), ("wide key", 95), ("bignum key", 94)] {
            let mut p = good_prog.clone();
            let f = &mut p.functions[0].ssa;
            let SsaTerm::Switch { val, cases, .. } = &mut f.blocks[0].term else { panic!("{what}") };
            match what {
                "no case" => cases.clear(),
                // Another value: an entry parameter that is no `Term` is refused before any row. This one
                // is refused by `usesTerm`, which comes before the rows too.
                "selector" => {
                    *val = ValId(f.val_types.len() as u32);
                    f.val_types.push(ValType::I64);
                }
                "wide key" => cases[0].key = SwitchKey::Small(1 << 40),
                _ => cases[0].key = SwitchKey::Small(i64::MAX),
            }
            let v = linear_check(&p, 0, t, &good, &no_mctx(&p));
            assert_eq!(v, LinearVerdict::Uncovered("Switch(non-Term, no case or wide key)"), "{what} {t:?}");
            let r = crate::mach_verify::cert::check_func_cert(&p, 0, t, &good, &cert);
            let r = r.expect_err(what);
            assert_eq!(r.why, why, "{what} {t:?}: {r:?}");
        }
    }
}

/// META-LOAD trusts that the runtime builds no local fun naming a function outside the program.
/// Two places build one: `beamrt_make_fun`, and the decoder of the external term format, which gives
/// a fun it does not know a descriptor with no code (`program::resolve_fun_entry`). In a certified
/// image both end the instance instead of naming one the program does not have
/// (`certified::gate_local_fun`, #2409). A certified image reaches the first (`MakeFun` is admitted,
/// on the cut route) and not the second: the one admitted builtin that decodes,
/// `erlang:get_module_info/1,2`, decodes attribute terms that `reflection_etf::allowed` let in. For the
/// decoder the gate stops more than that (`U-LOAD-ENTRY`), so before a builtin or NIF that decodes the
/// format is admitted, or `reflection_etf` allows a fun, that has to be settled. A builtin that
/// returns a value kept in the world builds none. The names below are the ones that decode today (`prim_inet:send/2,3`, which
/// decodes too, is in `certified_shadowed_is_derived_and_not_admitted`); a new one is caught by
/// `f0Builtins_sub_applyFreeBasis` (`Spec/ApplyFree.lean`), which fails to build for any builtin
/// admitted without a basis.
#[test]
fn make_fun_alone_makes_a_local_fun() {
    use super::table::{f0_builtin, rt_row};
    use crate::abi_names::native_thunk::NativeThunk;
    assert!(rt_row(NativeThunk::MakeFun).expect("a row").admitted);
    // `ApplyFun` is admitted on the cut route (proved in #2499; `APPLY-VIA-CALLFUN-MACH` closed by `ApplyUnwrapRow` / `ApplyFunRow`).
    assert!(rt_row(NativeThunk::ApplyFun).expect("a row").admitted);
    let decoders = [
        ("erlang", "binary_to_term", 1),
        ("erlang", "binary_to_term", 2),
        ("erts_debug", "dist_ext_to_term", 2),
        // a frame from another node: given to the first, or read by a connection the second makes
        ("erlang", "dist_ctrl_put_data", 2),
        ("erts_internal", "create_dist_channel", 3),
    ];
    for (m, f, a) in decoders {
        assert!(!f0_builtin(m, f, a), "{m}:{f}/{a}");
    }
}
