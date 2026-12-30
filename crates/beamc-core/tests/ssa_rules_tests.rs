use beamc_core::{
    lower_rt as rt,
    opt::ir,
    ssa::{self, verify, BlockId, PrimOp, SsaInstr, SsaTerm, SwitchCase, SwitchKey, SwitchKind, ValId},
};

#[test]
fn ssa_traversal_three_way_agreement() {
    let instrs = [
        SsaInstr::ConstSmall { dst: ValId(1), val: 1 },
        SsaInstr::ConstAtom { dst: ValId(1), atom_id: 1 },
        SsaInstr::ConstNil { dst: ValId(1) },
        SsaInstr::ConstFloatBits { dst: ValId(1), bits: 1 },
        SsaInstr::BoxI64 { dst: ValId(1), src: ValId(2) },
        SsaInstr::UnboxI64 { dst: ValId(1), src: ValId(2), fail: BlockId(3) },
        SsaInstr::Add { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), overflow: Some(BlockId(4)) },
        SsaInstr::Add { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), overflow: None },
        SsaInstr::Sub { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), overflow: Some(BlockId(4)) },
        SsaInstr::Sub { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), overflow: None },
        SsaInstr::Mul { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), overflow: Some(BlockId(4)) },
        SsaInstr::Mul { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), overflow: None },
        SsaInstr::IntDiv { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), fail: BlockId(4) },
        SsaInstr::IntRem { dst: ValId(1), lhs: ValId(2), rhs: ValId(3), fail: BlockId(4) },
        SsaInstr::CmpEq { dst: ValId(1), lhs: ValId(2), rhs: ValId(3) },
        SsaInstr::CmpLt { dst: ValId(1), lhs: ValId(2), rhs: ValId(3) },
        SsaInstr::MakeTuple { dst: ValId(1), elems: vec![ValId(2), ValId(17)], stack_alloc: false },
        SsaInstr::TupleGet { dst: ValId(1), tuple: ValId(2), idx: 1 },
        SsaInstr::MakeCons { dst: ValId(1), head: ValId(2), tail: ValId(3) },
        SsaInstr::ConsHead { dst: ValId(1), list: ValId(2) },
        SsaInstr::ConsTail { dst: ValId(1), list: ValId(2) },
        SsaInstr::CallDirect {
            dsts: vec![ValId(1), ValId(16)],
            callee: ssa::FuncId(0),
            args: vec![ValId(3), ValId(18)],
            exc: Some(BlockId(4)),
        },
        SsaInstr::CallDirect {
            dsts: vec![ValId(1), ValId(16)],
            callee: ssa::FuncId(0),
            args: vec![ValId(3), ValId(18)],
            exc: None,
        },
        SsaInstr::CallBif {
            dst: ValId(1),
            mod_atom: 1,
            fun_atom: 1,
            args: vec![ValId(4), ValId(19)],
            exc: Some(BlockId(5)),
        },
        SsaInstr::CallBif {
            dst: ValId(1),
            mod_atom: 1,
            fun_atom: 1,
            args: vec![ValId(4), ValId(19)],
            exc: None,
        },
        SsaInstr::CallApply {
            dst: ValId(1),
            mod_val: ValId(2),
            fun_val: ValId(3),
            args: vec![ValId(4), ValId(19)],
            exc: Some(BlockId(5)),
        },
        SsaInstr::CallApply {
            dst: ValId(1),
            mod_val: ValId(2),
            fun_val: ValId(3),
            args: vec![ValId(4), ValId(19)],
            exc: None,
        },
        SsaInstr::Send { dst: ValId(1), pid: ValId(2), msg: ValId(3), move_unique: false },
        SsaInstr::RecvPeek { dst: ValId(1), has_msg: ValId(2) },
        SsaInstr::RecvWait { timeout: Some(ValId(1)), timeout_bb: Some(BlockId(2)) },
        SsaInstr::RecvWait { timeout: None, timeout_bb: None },
        SsaInstr::RecvRemove,
        SsaInstr::RedsCheck { cost: 1 },
        SsaInstr::HeapCheck { words: 1 },
        SsaInstr::Line { line: 1 },
        SsaInstr::ConstLiteral { dst: ValId(1), lit: 1 },
        SsaInstr::MakeFun { dst: ValId(1), callee: ssa::FuncId(0), free: vec![ValId(3), ValId(18)] },
        SsaInstr::CallFun {
            dst: ValId(1),
            fun_val: ValId(2),
            args: vec![ValId(3), ValId(18)],
            exc: Some(BlockId(4)),
        },
        SsaInstr::CallFun {
            dst: ValId(1),
            fun_val: ValId(2),
            args: vec![ValId(3), ValId(18)],
            exc: None,
        },
        SsaInstr::Prim {
            dsts: vec![ValId(1), ValId(16)],
            op: PrimOp::TestArity(1),
            args: vec![ValId(3), ValId(18)],
            fail: Some(BlockId(4)),
        },
        SsaInstr::Prim {
            dsts: vec![ValId(1), ValId(16)],
            op: PrimOp::TestArity(1),
            args: vec![ValId(3), ValId(18)],
            fail: None,
        },
    ];
    assert_eq!(instrs.len(), 41);

    let mut comparisons = 0usize;
    for ins in &instrs {
        let mut a = Vec::new();
        let mut b = Vec::new();
        let mut c = Vec::new();
        verify::instr_defs(ins, &mut a);
        ir::instr_defs(ins, &mut b);
        rt::instr_defs(ins, &mut c);
        assert_eq!(a, b, "defs verify vs ir: {ins:?}");
        assert_eq!(b, c, "defs ir vs rt: {ins:?}");
        comparisons += 1;

        a.clear();
        b.clear();
        c.clear();
        verify::instr_uses(ins, &mut a);
        ir::instr_uses(ins, &mut b);
        rt::instr_uses(ins, &mut c);
        assert_eq!(a, b, "uses verify vs ir: {ins:?}");
        assert_eq!(b, c, "uses ir vs rt: {ins:?}");
        comparisons += 1;

        let ea = verify::instr_edge(ins);
        let eb = ir::instr_side_exit(ins);
        let ec = rt::instr_side_exit(ins);
        assert_eq!(ea, eb, "edge verify vs ir: {ins:?}");
        assert_eq!(eb, ec, "edge ir vs rt: {ins:?}");
        comparisons += 1;
    }

    let terms = [
        SsaTerm::Return(vec![ValId(1), ValId(16)]),
        SsaTerm::Jump { target: BlockId(1), args: vec![ValId(2), ValId(17)] },
        SsaTerm::Branch {
            cond: ValId(1),
            then_bb: BlockId(2),
            then_args: vec![ValId(3), ValId(18)],
            else_bb: BlockId(4),
            else_args: vec![ValId(5), ValId(20)],
        },
        SsaTerm::TailCallDirect { callee: ssa::FuncId(0), args: vec![ValId(2), ValId(17)] },
        SsaTerm::Raise { class: 1, reason: ValId(2) },
        SsaTerm::Unreachable,
        SsaTerm::Switch {
            val: ValId(1),
            kind: SwitchKind::Exact,
            cases: vec![SwitchCase {
                key: SwitchKey::Small(9),
                target: BlockId(10),
                args: vec![ValId(11)],
            }],
            default: BlockId(4),
            default_args: vec![ValId(5), ValId(20)],
        },
        SsaTerm::TailCallApply {
            mod_val: ValId(1),
            fun_val: ValId(2),
            args: vec![ValId(3), ValId(18)],
        },
        SsaTerm::TailCallFun { fun_val: ValId(1), args: vec![ValId(2), ValId(17)] },
        SsaTerm::TailCallBif { mod_atom: 1, fun_atom: 1, args: vec![ValId(3), ValId(18)] },
    ];
    assert_eq!(terms.len(), 10);

    for t in &terms {
        let mut a = Vec::new();
        let mut b = Vec::new();
        let mut c = Vec::new();
        verify::term_uses(t, &mut a);
        ir::term_uses(t, &mut b);
        rt::term_uses(t, &mut c);
        assert_eq!(a, b, "term_uses verify vs ir: {t:?}");
        assert_eq!(b, c, "term_uses ir vs rt: {t:?}");
        comparisons += 1;

        let mut x = Vec::new();
        let mut y = Vec::new();
        let mut z = Vec::new();
        verify::term_succs(t, &mut x);
        ir::term_succs(t, &mut y);
        rt::term_succs(t, &mut z);
        let xx: Vec<BlockId> = x.iter().map(|p| p.0).collect();
        assert_eq!(xx, y, "term_succs verify vs ir: {t:?}");
        assert_eq!(y, z, "term_succs ir vs rt: {t:?}");
        comparisons += 1;
    }

    assert_eq!(comparisons, 143);
}

fn make_fn(
    arity: u16,
    param_types: Vec<ssa::ValType>,
    val_types: Vec<ssa::ValType>,
    blocks: Vec<ssa::SsaBlock>,
) -> ssa::SsaFunction {
    ssa::SsaFunction {
        id: ssa::FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity,
        conv: ssa::CallConv::Boxed,
        param_types,
        ret_types: vec![ssa::ValType::Term],
        blocks,
        val_types,
    }
}

#[test]
fn entry_structure_and_segmented_cfg_agreement() {
    use beamc_core::opt::{cfg, wf};

    let ok_fn = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::Term],
        vec![ssa::SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![SsaInstr::RedsCheck { cost: 1 }],
            term: SsaTerm::Return(vec![ValId(0)]),
        }],
    );
    let ok_prog = ssa::SsaProgram {
        functions: vec![ok_fn.clone()],
        atom_table: vec!["a".into()],
        ..Default::default()
    };
    assert!(verify::verify_function(&ok_fn).is_ok());
    assert!(wf::check_function(&ok_prog, 0).is_ok());
    assert!(rt::verify_function_shape(&ok_fn).is_ok());

    let no_blocks = make_fn(0, vec![], vec![], vec![]);
    let no_blocks_prog = ssa::SsaProgram {
        functions: vec![no_blocks.clone()],
        atom_table: vec!["a".into()],
        ..Default::default()
    };
    assert!(verify::verify_function(&no_blocks).is_err());
    assert!(wf::check_function(&no_blocks_prog, 0).is_err());
    assert!(rt::verify_function_shape(&no_blocks).is_err());
    let empty_sg = cfg::build_seg(&no_blocks);
    assert!(!empty_sg.block_reachable(0));

    let arity_bad = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::Term],
        vec![ssa::SsaBlock {
            id: BlockId(0),
            params: vec![],
            instrs: vec![],
            term: SsaTerm::Unreachable,
        }],
    );
    let arity_bad_prog = ssa::SsaProgram {
        functions: vec![arity_bad.clone()],
        atom_table: vec!["a".into()],
        ..Default::default()
    };
    assert!(verify::verify_function(&arity_bad).is_err());
    assert!(wf::check_function(&arity_bad_prog, 0).is_err());
    assert!(rt::verify_function_shape(&arity_bad).is_err());

    let range_bad = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![],
        vec![ssa::SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Unreachable,
        }],
    );
    let range_bad_prog = ssa::SsaProgram {
        functions: vec![range_bad.clone()],
        atom_table: vec!["a".into()],
        ..Default::default()
    };
    assert!(verify::verify_function(&range_bad).is_err());
    assert!(wf::check_function(&range_bad_prog, 0).is_err());
    assert!(rt::verify_function_shape(&range_bad).is_err());

    let type_bad = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::I64],
        vec![ssa::SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Unreachable,
        }],
    );
    let type_bad_prog = ssa::SsaProgram {
        functions: vec![type_bad.clone()],
        atom_table: vec!["a".into()],
        ..Default::default()
    };
    assert!(verify::verify_function(&type_bad).is_err());
    assert!(wf::check_function(&type_bad_prog, 0).is_err());
    assert!(rt::verify_function_shape(&type_bad).is_err());

    // Lowering shape checker preserves original diagnostic precedence: block-id mismatch
    // is reported before entry parameter type mismatch when both are present.
    let multi_err = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::I64],
        vec![ssa::SsaBlock {
            id: BlockId(7),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Unreachable,
        }],
    );
    let shape_err = rt::verify_function_shape(&multi_err).unwrap_err();
    assert!(
        shape_err.message.contains("block id does not match its index"),
        "unexpected diagnostic: {}",
        shape_err.message
    );

    // Segmented CFG dominance: value defined by a side-exiting instruction is available
    // on the fall-through segment, NOT on the side-exit target.
    let seg_fn = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::Term, ssa::ValType::I64, ssa::ValType::Term],
        vec![
            ssa::SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0)],
                instrs: vec![
                    SsaInstr::UnboxI64 { dst: ValId(1), src: ValId(0), fail: BlockId(1) },
                    SsaInstr::BoxI64 { dst: ValId(2), src: ValId(1) },
                ],
                term: SsaTerm::Return(vec![ValId(2)]),
            },
            ssa::SsaBlock {
                id: BlockId(1),
                params: vec![],
                instrs: vec![],
                term: SsaTerm::Return(vec![ValId(0)]),
            },
            ssa::SsaBlock {
                id: BlockId(2),
                params: vec![],
                instrs: vec![],
                term: SsaTerm::Unreachable,
            },
        ],
    );
    let sg = cfg::build_seg(&seg_fn);
    let defs = cfg::def_sites(&seg_fn);
    assert!(sg.block_reachable(0));
    assert!(sg.block_reachable(1));
    assert!(!sg.block_reachable(2));
    assert!(sg.available(&seg_fn, defs[1], 0, 1));
    assert!(!sg.available(&seg_fn, defs[1], 1, 0));
    assert!(sg.available(&seg_fn, defs[0], 0, 1));
    assert!(sg.available(&seg_fn, defs[0], 1, 0));
}

#[test]
fn direct_callee_and_make_fun_enumeration() {
    use beamc_core::{mach, opt::callgraph};

    let f0 = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::Term; 5],
        vec![ssa::SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![
                SsaInstr::MakeFun { dst: ValId(1), callee: ssa::FuncId(1), free: vec![] },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(2)],
                    callee: ssa::FuncId(1),
                    args: vec![ValId(0)],
                    exc: None,
                },
                SsaInstr::MakeFun { dst: ValId(3), callee: ssa::FuncId(99), free: vec![] },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(4)],
                    callee: ssa::FuncId(1),
                    args: vec![ValId(2)],
                    exc: None,
                },
            ],
            term: SsaTerm::TailCallDirect { callee: ssa::FuncId(98), args: vec![ValId(4)] },
        }],
    );
    let mut f1 = make_fn(
        1,
        vec![ssa::ValType::Term],
        vec![ssa::ValType::Term],
        vec![ssa::SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(0)]),
        }],
    );
    f1.id = ssa::FuncId(1);

    // Raw enumeration in compact_cold_summary preserves order, duplicates, and out-of-range ids.
    let summary = mach::compact_cold_summary(&f0);
    assert_eq!(summary.callees, vec![1, 1, 98]);
    assert_eq!(summary.make_funs, vec![1, 99]);

    // Bounded enumeration filters to `< nf` while preserving order and duplicates.
    let (made, callees) = callgraph::scan_function_refs(&f0, 2);
    assert_eq!(made, vec![1]);
    assert_eq!(callees, vec![1, 1]);

    let prog = ssa::SsaProgram {
        functions: vec![f0, f1],
        atom_table: vec!["a".into()],
        ..Default::default()
    };
    let at = callgraph::address_taken(&prog);
    assert!(!at.contains(0));
    assert!(at.contains(1));
    assert_eq!(callgraph::callees(&prog), vec![vec![1, 1], vec![]]);
}

#[test]
fn loop_reduction_check_strict_agreement() {
    use beamc_core::opt::{self, cfg};

    let reds = |cost| SsaInstr::RedsCheck { cost };
    let call = || SsaInstr::CallBif {
        dst: ValId(1),
        mod_atom: 0,
        fun_atom: 0,
        args: vec![ValId(0)],
        exc: Some(BlockId(1)),
    };
    let jump = || SsaTerm::Jump { target: BlockId(1), args: vec![] };

    let cases = [
        ("none", vec![], false, true),
        ("one", vec![reds(1)], false, false),
        ("zero", vec![reds(0)], false, true),
        ("late", vec![call(), reds(1)], true, true),
        ("early", vec![reds(1), call()], true, false),
    ];

    for (name, ins, side, expect_cycle) in cases {
        let f = make_fn(
            1,
            vec![ssa::ValType::Term],
            vec![ssa::ValType::Term; if side { 2 } else { 1 }],
            vec![
                ssa::SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![reds(1)],
                    term: jump(),
                },
                ssa::SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: ins,
                    term: if side { SsaTerm::Return(vec![ValId(1)]) } else { jump() },
                },
            ],
        );
        let v = verify::verify_code(&f);
        assert!(v == verify::VERIFY_OK || v == verify::VERIFY_CYCLE, "{name}: {v}");
        assert_eq!(cfg::has_reds_free_cycle(&f), expect_cycle, "{name}: opt cfg");
        assert_eq!(v == verify::VERIFY_CYCLE, expect_cycle, "{name}: ssa verify");
        assert_eq!(rt::verify_cycle_reductions(&f).is_err(), expect_cycle, "{name}: lower_rt");
        let prog = ssa::SsaProgram {
            functions: vec![f.clone()],
            atom_table: vec!["a".into()],
            ..Default::default()
        };
        let run = opt::opt_begin_checked(&prog, &beamc_core::witness::ProgramWitness::default());
        assert_eq!(opt::soft_rt_ok_one(&run, 0), !expect_cycle, "{name}: soft_rt_ok_one");
        let fixed = rt::insert_cycle_reductions(&f);
        assert!(rt::verify_cycle_reductions(&fixed).is_ok(), "{name}: after insert");
        assert!(!cfg::has_reds_free_cycle(&fixed), "{name}: opt cfg after insert");
    }
}
