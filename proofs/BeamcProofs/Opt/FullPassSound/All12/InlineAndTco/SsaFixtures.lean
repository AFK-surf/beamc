import BeamcProofs.Opt.FullPassSound.All12.ArithmeticRun

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)

/-- Atom table for the 2-function `CallDirect` inlining witness (`m:main/1` calling `m:helper/1`). -/
def inlineAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "main", "helper", "erlang", "load_nif"] (by scalar_tac)

/-- Caller function `m:main/1` before inlining: `v1 = CallDirect m:helper/1 [v0]; Return [v1]`. -/
def inlineMainBeforeFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .CallDirect (alloc.vec.Vec.from [1#u32] (by scalar_tac)) 1#u32
                (alloc.vec.Vec.from [0#u32] (by scalar_tac)) none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Callee function `m:helper/1`: `v1 = ConstSmall 15; Return [v1]`. -/
def inlineHelperFn : ssa.SsaFunction :=
  { id := 1#u32
    mod_atom := 25#u32
    fun_atom := 27#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 1#u32 15#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- 2-function `BeamcCore` SSA program before real `opt.optimize_program_with_stats`. -/
def inlineBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [inlineMainBeforeFn, inlineHelperFn] (by scalar_tac)
    atom_table := inlineAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `ProgramWitness` instructing `opt.optimize_program_with_stats` to inline
`m:helper/1` into `m:main/1` at `(block := 0, instr_idx := 0)`. -/
def inlineWitness : witness.ProgramWitness :=
  { emptyProgramWitness with
    inline_sites := alloc.vec.Vec.from
      [ { caller := 0#u32, block := 0#u32, instr_idx := 0#u32, callee := 1#u32 } ] (by scalar_tac) }

/-- `m:main/1` after real `opt.optimize_program_with_stats`: `CallDirect` is
inlined and collapsed by `cleanup` into `ConstSmall 3 15; Return [3]`. -/
def inlineMainAfterFn : ssa.SsaFunction :=
  { inlineMainBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 3#u32 15#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [3#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term] (by scalar_tac) }

/-- 2-function `BeamcCore` SSA program after real `opt.optimize_program_with_stats`. -/
def inlineAfterProg : ssa.SsaProgram :=
  { inlineBeforeProg with
    functions := alloc.vec.Vec.from [inlineMainAfterFn, inlineHelperFn] (by scalar_tac) }

/-- Exact `OptStats` returned by real `opt.optimize_program_with_stats` on
`inlineBeforeProg` + `inlineWitness` (`inlined = 1`, `fell_back = false`). -/
def inlineExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 1#u32
    tco_loops := 0#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
    licm_hoisted := 0#u32
    unboxed := 0#u32
    sroa_phis := 0#u32
    spec_loops := 0#u32
    escape :=
      { stack_alloc := 0#u32
        move_on_send := 0#u32
        inplace_reuse_verified := 0#u32
        rejected := 0#u32 }
    flags_cleared := 0#u32
    bs_starts_hoisted := 0#u32
    spec_returns := 0#u32
    boxes_sunk := 0#u32
    fell_back := false
    opt_verify_on := false
    opt_verify_validated := 0#u32
    opt_verify_rejected := 0#u32
    opt_verify_reject_fn := 0#u32
    opt_verify_reject_pass := 0#u8
    opt_verify_reject_code := 0#u8 }

theorem inlineAfterProg_ne_inlineBeforeProg : inlineAfterProg ≠ inlineBeforeProg := by
  intro h
  have hfn := congrArg (fun p => p.functions.val) h
  simp [inlineAfterProg, inlineBeforeProg, inlineMainAfterFn, inlineMainBeforeFn] at hfn
  have hlen := congrArg (fun v => v.val.length) hfn.2
  simp at hlen

/-- Atom table for the self-tail-call `tco` witness (`m:loop/1`). -/
def tcoAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "m", "loop", "erlang", "load_nif"] (by scalar_tac)

/-- Self-tail-recursive function `m:loop/1` before `tco`: `b0(0): [RedsCheck 1]; TailCallDirect 0 [0]`. -/
def tcoBeforeFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from [ .RedsCheck 1#u32 ] (by scalar_tac)
          term := .TailCallDirect 0#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term] (by scalar_tac) }

/-- `m:loop/1` after real `opt.optimize_program_with_stats`: `TailCallDirect 0 [0]`
is rewritten by `opt.tco.tco` into a self-loop `b0(1): Jump 1 []; b1(): [RedsCheck 1]; Jump 1 []`. -/
def tcoAfterFn : ssa.SsaFunction :=
  { tcoBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [ .RedsCheck 1#u32 ] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.new _) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- `BeamcCore` SSA program before real `opt.optimize_program_with_stats` (`tco`). -/
def tcoBeforeProg : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [tcoBeforeFn] (by scalar_tac)
    atom_table := tcoAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 1#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

/-- `BeamcCore` SSA program after real `opt.optimize_program_with_stats` (`tco`). -/
def tcoAfterProg : ssa.SsaProgram :=
  { tcoBeforeProg with
    functions := alloc.vec.Vec.from [tcoAfterFn] (by scalar_tac) }

/-- Exact `OptStats` returned by real `opt.optimize_program_with_stats` on
`tcoBeforeProg` + `emptyProgramWitness` (`tco_loops = 1`, `fell_back = false`). -/
def tcoExpectedStats : opt.OptStats :=
  { facts_accepted := 0#u32
    facts_rejected := 0#u32
    inlined := 0#u32
    tco_loops := 1#u32
    sroa_sites := 0#u32
    dual_abi := 0#u32
    gvn_removed := 0#u32
    licm_hoisted := 0#u32
    unboxed := 0#u32
    sroa_phis := 0#u32
    spec_loops := 0#u32
    escape :=
      { stack_alloc := 0#u32
        move_on_send := 0#u32
        inplace_reuse_verified := 0#u32
        rejected := 0#u32 }
    flags_cleared := 0#u32
    bs_starts_hoisted := 0#u32
    spec_returns := 0#u32
    boxes_sunk := 0#u32
    fell_back := false
    opt_verify_on := false
    opt_verify_validated := 0#u32
    opt_verify_rejected := 0#u32
    opt_verify_reject_fn := 0#u32
    opt_verify_reject_pass := 0#u8
    opt_verify_reject_code := 0#u8 }

theorem tcoAfterProg_ne_tcoBeforeProg : tcoAfterProg ≠ tcoBeforeProg := by
  intro h
  have hfn := congrArg (fun p => p.functions.val) h
  simp [tcoAfterProg, tcoBeforeProg, tcoAfterFn, tcoBeforeFn] at hfn
  have hlen := congrArg (fun v => v.val.length) hfn.2
  simp at hlen

end BeamcProofs.Opt.FullPassSound.InlineAndTco
