use beamc_core::lower_rt::lower_program;
use beamc_core::opt::optimize_program_with_stats;
use beamc_core::ssa::{
    verify_function, BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaProgram,
    SsaTerm, ValId, ValType, WELL_KNOWN_ATOM_NAMES,
};
use beamc_core::witness::{FuncTypeWitness, ProgramWitness, SroaReturnPlan};
use beamc_core::Target;

#[test]
fn optimizer_adopts_tuple_return_worker_with_overlapping_abi_hint() {
    let mut atom_table = WELL_KNOWN_ATOM_NAMES.map(String::from).to_vec();
    let module = atom_table.len() as u32;
    atom_table.extend(["m".to_owned(), "singleton".to_owned()]);
    let function = SsaFunction {
        id: FuncId(0),
        mod_atom: module,
        fun_atom: module + 1,
        arity: 1,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term],
        ret_types: vec![ValType::Term],
        blocks: vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![
                SsaInstr::HeapCheck { words: 2 },
                SsaInstr::MakeTuple {
                    dst: ValId(1),
                    elems: vec![ValId(0)],
                    stack_alloc: false,
                },
            ],
            term: SsaTerm::Return(vec![ValId(1)]),
        }],
        val_types: vec![ValType::Term, ValType::Term],
    };
    let input = SsaProgram {
        atom_table,
        functions: vec![function],
        exports: vec![(module, module + 1, 1, FuncId(0))],
        literals: vec![],
        on_load: vec![],
        records: vec![],
    };
    let witness = ProgramWitness {
        sroa_returns: vec![SroaReturnPlan {
            func: FuncId(0),
            arity: 1,
        }],
        type_hints: vec![FuncTypeWitness {
            func: FuncId(0),
            specialize_unboxed: true,
            param_types: vec![ValType::I64],
            ret_types: vec![ValType::Term],
        }],
        ..ProgramWitness::default()
    };

    verify_function(&input.functions[0]).unwrap();
    let (output, stats) = optimize_program_with_stats(&input, &witness).unwrap();
    assert!(!stats.fell_back);
    assert_eq!(stats.dual_abi, 0);
    assert_eq!(output.exports, input.exports);
    let [wrapper, worker] = output.functions.as_slice() else {
        panic!("expected the boxed wrapper and one SROA worker");
    };
    assert!(matches!(
        &wrapper.blocks[0].instrs[..],
        [
            SsaInstr::CallDirect {
                callee: FuncId(1),
                ..
            },
            SsaInstr::HeapCheck { .. },
            SsaInstr::MakeTuple { .. }
        ]
    ));
    assert_eq!(worker.conv, CallConv::UnboxedWorker);
    assert_eq!(worker.blocks[0].term, SsaTerm::Return(vec![ValId(0)]));
    verify_function(wrapper).unwrap();
    verify_function(worker).unwrap();
    for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
        lower_program(&input, target).unwrap();
        lower_program(&output, target).unwrap();
    }
}
