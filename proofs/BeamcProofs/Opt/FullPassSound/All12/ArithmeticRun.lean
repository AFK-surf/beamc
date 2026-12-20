import BeamcCore.Opt.Stages

open Aeneas Aeneas.Std BeamcCore.Opt Result

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

/-- Concrete `BeamcCore` SSA function before `opt.fold_one`:
computes `v2 = ConstSmall 15; v3 = ConstSmall 12; v4 = Add v2 v3 none; Return [v4]`. -/
def arithFoldBeforeFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 25#u32
    fun_atom := 26#u32
    arity := 2#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 2#u32 15#i64,
              .ConstSmall 3#u32 12#i64,
              .Add 4#u32 2#u32 3#u32 none ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [4#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term, .Term, .Term, .Term] (by scalar_tac) }

/-- Concrete `BeamcCore` SSA function after real `opt.fold_one` (`fold_function` + `cleanup`):
`Add 4 2 3 none` is constant-folded to `ConstSmall 4 27#i64` and dead `ConstSmall 2`/`3`
are eliminated by `cleanup`. -/
def arithFoldAfterFn : ssa.SsaFunction :=
  { arithFoldBeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from
            [ .ConstSmall 4#u32 27#i64 ] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [4#u32] (by scalar_tac)) } ] (by scalar_tac) }

def arithAtomTable : alloc.vec.Vec String :=
  alloc.vec.Vec.from
    ["false", "true", "ok", "error", "undefined", "badarg", "badarith",
     "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
     "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill",
     "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled",
     "arith", "sum", "erlang", "+", "load_nif"] (by scalar_tac)

def mkArithCoreProg (fn : ssa.SsaFunction) : ssa.SsaProgram :=
  { functions := alloc.vec.Vec.from [fn] (by scalar_tac)
    atom_table := arithAtomTable
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 2#u32, 0#u32)] (by scalar_tac)
    on_load := alloc.vec.Vec.new _ }

def arithFoldBeforeProg : ssa.SsaProgram := mkArithCoreProg arithFoldBeforeFn
def arithFoldAfterProg : ssa.SsaProgram := mkArithCoreProg arithFoldAfterFn

def arithFoldInitFacts : opt.facts.Facts :=
  { vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any, .Any, .Any, .Any, .Any] (by scalar_tac)] (by scalar_tac)
    rets := alloc.vec.Vec.from
      [alloc.vec.Vec.from [.Any] (by scalar_tac)] (by scalar_tac)
    exec := alloc.vec.Vec.from
      [{ words := alloc.vec.Vec.from [1#u64] (by scalar_tac) }] (by scalar_tac)
    accepted := ⟨alloc.vec.Vec.new _⟩ }

def arithFoldAfterFacts : opt.facts.Facts :=
  { arithFoldInitFacts with
    vals := alloc.vec.Vec.from
      [alloc.vec.Vec.from
        [.Any, .Any, .SmallInt 15#i64 15#i64, .SmallInt 12#i64 12#i64, .SmallInt 27#i64 27#i64]
        (by scalar_tac)] (by scalar_tac) }

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages

namespace BeamcProofs.Opt.FullPassSound.RealOptimizeProgram

open BeamcProofs.Opt.FullPassSound.ProductionDriverStages

/-- Empty `ProgramWitness` used to drive the real parameter-free
`opt.optimize_program` on `arithFoldBeforeProg`. -/
def emptyProgramWitness : witness.ProgramWitness where
  type_hints := alloc.vec.Vec.new _
  inline_sites := alloc.vec.Vec.new _
  escape_hints := alloc.vec.Vec.new _
  regalloc := alloc.vec.Vec.new _
  value_facts := alloc.vec.Vec.new _
  sroa_returns := alloc.vec.Vec.new _
  noescape_params := alloc.vec.Vec.new _
  cut_certs := alloc.vec.Vec.new _

/-- Real ill-formed `ssa.SsaProgram`: exports `(25, 26, 2, 99)` referring to an
out-of-range function id `99` (with `functions := []`), rejected directly by the
real Aeneas-extracted production validator `opt.wf.check_program`. -/
def illFormedExportProg : ssa.SsaProgram :=
  { arithFoldBeforeProg with
    functions := alloc.vec.Vec.new _
    exports := alloc.vec.Vec.from [(25#u32, 26#u32, 2#u32, 99#u32)] (by scalar_tac) }

namespace ArithmeticRun

section InitialStats
attribute [local cbv_opaque] Std.bind Result.ok
attribute [local cbv_eval] Std.bind_ok

private def checkedInitialStats :
    {stats : opt.OptStats // opt.OptStats.Insts.CoreDefaultDefault.default = ok stats} :=
  ⟨_, by conv_lhs => cbv⟩

/-- The exact default counters returned by the extracted optimizer. -/
def initialStats : opt.OptStats := checkedInitialStats.val

end InitialStats

def begunRun : opt.OptRun where
  p := arithFoldBeforeProg
  fx := { arithFoldInitFacts with accepted := ⟨alloc.vec.Vec.from [0#u64] (by scalar_tac)⟩ }
  st := initialStats
  origin := alloc.vec.Vec.new _
  input_bad := ⟨alloc.vec.Vec.from [0#u64] (by scalar_tac)⟩
  keys := alloc.vec.Vec.new _
  specs := alloc.vec.Vec.new _
  no_spec := ⟨alloc.vec.Vec.new _⟩
  fell_back := false
  empty := false

def foldedRun : opt.OptRun :=
  { begunRun with
    p := arithFoldAfterProg
    fx := { arithFoldAfterFacts with accepted := begunRun.fx.accepted }
    origin := alloc.vec.Vec.from [0#u32] (by scalar_tac) }

def readyRun : opt.OptRun :=
  { foldedRun with no_spec := ⟨alloc.vec.Vec.from [0#u64, 0#u64] (by scalar_tac)⟩ }

end ArithmeticRun

end BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
