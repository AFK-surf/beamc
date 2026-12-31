import BeamcProofs.Sim.BeamToSsa.LiftF0EmitData
import BeamcProofs.Sim.BeamToSsa.LiftHandlerStack
import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! The lifter's emitters on the BIF instructions: `bif0` (9), `bif1`–`bif3` (10, 11, 185) and
`gc_bif1`–`gc_bif3` (124, 125, 152). With fail label 0 (`LiftAdmit.noFailShape`) and no handler open, a call
has no failure edge, so its row, the call of the BIF or the `+`, `-`, `*` the lifter makes of it, is an F0
row. `LiftF0EmitFlow.lean` collects these cases with the other opcodes (`emits_wide`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit

variable {direct made : ssa.FuncId → Nat → Prop}

open private select_bif_arithmetic emit_bif_result from BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! ## The row of a BIF call -/

/-- The arithmetic choice leaves the compiler state alone. -/
theorem select_state {state ready : FnLift} {input : LiftInput} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp}
    (run : select_bif_arithmetic state input m f args edge = ok (ready, chosen)) : ready = state := by
  have finish {op : Option ssa.lift.ArithmeticOp} (h : ok (state, op) = ok (ready, chosen)) : ready = state :=
    (Prod.mk.inj (Result.ok_injective h)).1.symm
  unfold select_bif_arithmetic at run
  by_cases foundEdge : core.option.Option.is_none edge
  · simp only [foundEdge, ite_true] at run
    by_cases two : alloc.vec.Vec.len args = 2#usize
    · simp only [two, ite_true] at run
      obtain ⟨erlang, _, run⟩ := (bind_eq_ok _ _ _).mp run
      by_cases erlangModule : m = erlang
      · simp only [erlangModule, ite_true, lift, bind_ok] at run
        obtain ⟨atom, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨text, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨add, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases add
        · simp only [Bool.false_eq_true, ite_false] at run
          obtain ⟨sub, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases sub
          · simp only [Bool.false_eq_true, ite_false] at run
            obtain ⟨mul, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases mul
            · simp only [Bool.false_eq_true, ite_false, bind_ok] at run
              exact finish run
            · simp only [ite_true, bind_ok] at run
              exact finish run
          · exact finish run
        · exact finish run
      · simp only [erlangModule, ite_false] at run
        exact finish run
    · simp only [two, ite_false] at run
      exact finish run
  · simp only [foundEdge] at run
    exact finish run

/-- The row of a BIF call (with or without a failure edge) is an F0 row. -/
theorem bif_instr_f0 {d : ssa.ValId} {m f : U32} {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (noArithEdge : chosen.isSome → edge = none)
    (built : ssa.lift.bif_instr d m f args edge chosen = ok ins) : F0Emit direct made ins := by
  cases chosen with
  | none =>
    obtain rfl := (Result.ok_injective built).symm
    trivial
  | some op =>
    have he : edge = none := noArithEdge rfl
    subst he
    cases op <;> simp only [ssa.lift.bif_instr] at built <;>
      obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built <;>
      obtain ⟨_, _, built⟩ := (bind_eq_ok _ _ _).mp built <;>
      obtain rfl := (Result.ok_injective built).symm <;> trivial

/-- The arithmetic choice returns `some op` only when `edge = none`. -/
theorem select_no_edge {state ready : FnLift} {input : LiftInput} {m f : U32}
    {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp}
    (run : select_bif_arithmetic state input m f args edge = ok (ready, chosen)) :
    chosen.isSome → edge = none := by
  unfold select_bif_arithmetic at run
  by_cases foundEdge : core.option.Option.is_none edge
  · intro _
    cases edge with
    | none => rfl
    | some _ => simp [core.option.Option.is_none] at foundEdge
  · simp only [foundEdge, Bool.false_eq_true, ite_false] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simp

/-- `trampoline` appends a block of no rows that jumps to the label's block. -/
private theorem bif_trampoline_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (lab : U32) (at' : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.trampoline s input lab at') (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.trampoline at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r val else (Steps.refl good)
  obtain ⟨tb, args⟩ := val
  reduce_at run
  obtain ⟨⟨t, s1⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := (new_block_good s good _ newRun).1
  obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact first.trans (rows_set_term_at s1 i first.1 idxRun (.Jump tb args) trivial)

/-- A fresh value, the row and the write of the destination. -/
theorem emit_bif_result_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (m f : U32)
    (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (dst : beam.BeamArg) (idx : Usize)
    (good : Good direct made avoid rows s) :
    Post (emit_bif_result s input m f args edge dst idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold emit_bif_result at run
  obtain ⟨⟨value, s1⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := new_val_steps s _ good _ newRun
  try simp only [uncurry_apply_pair] at run
  obtain ⟨⟨s2, chosen⟩, choose, run⟩ := (bind_eq_ok _ _ _).mp run
  try simp only [uncurry_apply_pair] at run
  rw [select_state choose] at run
  obtain ⟨ins, build, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.trans (emit_f0 s1 ins (bif_instr_f0 (select_no_edge choose) build) first.1 s3 emitRun)
  exact second.trans (write_steps s3 input dst value idx second.1 _ run)

/-- `lift_bif` with any fail label (`0` or non-zero) and no handler open. -/
theorem lift_bif_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (failLab : U32) (bifArg : beam.BeamArg)
    (args : Slice beam.BeamArg) (dst : beam.BeamArg) (idx : Usize) (good : Good direct made avoid rows s)
    (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_bif s input (.Label failLab) bifArg args dst idx)
      (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_bif at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r mfa else (Steps.refl good)
  obtain ⟨m, f⟩ := mfa
  reduce_at run
  obtain ⟨⟨r1, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_list_steps s input args idx good _ readRun
  have stack1 : s1.hstack = s.hstack := LiftStackFields.Worker.read_list s input args idx _ readRun
  try_ok r1 values else first
  obtain ⟨effect, _, run⟩ := (bind_eq_ok _ _ _).mp run
  by_cases total : effect.bif_total
  · simp only [total, ite_true] at run
    change emit_bif_result s1 input m f values none dst idx = _ at run
    exact first.trans (emit_bif_result_steps s1 input m f values none dst idx first.1 _ run)
  · simp only [total] at run
    obtain ⟨⟨r2, s2⟩, failRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second : Steps direct made avoid rows s s2 := by
      by_cases hz : failLab = 0#u32
      · subst hz
        have edge : FnLift.fail_edge s1 input (.Label 0#u32) idx = ok (.Ok none, s1) := by
          unfold FnLift.fail_edge
          exact exc_edge_empty s1 input idx (by rw [stack1]; exact noHandler)
        rw [edge] at failRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective failRun)
        exact first
      · unfold FnLift.fail_edge at failRun
        dsimp only at failRun
        split at failRun
        · exact absurd rfl hz
        · obtain ⟨⟨tr, s1'⟩, trampRun, failRun⟩ := (bind_eq_ok _ _ _).mp failRun
          have tstep := first.trans (bif_trampoline_steps s1 input failLab idx first.1 _ trampRun)
          cases tr with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at failRun
            exact failRun.2 ▸ tstep
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at failRun
            exact failRun.2 ▸ tstep
    try_ok r2 edge else second
    reduce_at run
    change emit_bif_result s2 input m f values edge dst idx = _ at run
    exact second.trans (emit_bif_result_steps s2 input m f values edge dst idx second.1 _ run)

/-! ## The dispatcher's arms (`lift_named_call`) -/

/-- The BIF instructions with operands. -/
def namedBifOps : List U16 := [10#u16, 11#u16, 185#u16, 124#u16, 125#u16, 152#u16]

private theorem first_operand {a : Slice beam.BeamArg} {x y : beam.BeamArg} (at0 : a.val[0]? = some x)
    (read : Slice.index_usize a 0#usize = ok y) : y = x := by
  obtain ⟨inside, is⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
  have found : a.val[0]? = some y := by
    rw [is]
    exact List.getElem?_eq_getElem inside
  exact Option.some.inj (found.symm.trans at0)

theorem lift_named_bif_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (mem : op ∈ namedBifOps) (hasFail : ∃ l, a.val[0]? = some (.Label l))
    (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_named_call s input a op idx) (fun out => Steps direct made avoid rows s out.2) := by
  obtain ⟨failLab, failAt0⟩ := hasFail
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  simp only [namedBifOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨failure, failRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, bifRun, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [first_operand failAt0 failRead] at bifRun
    have step := lift_bif_steps s input failLab _ _ _ idx good noHandler _ bifRun
    try_ok r _u else step
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step

/-- `bif0`: the import has no operands and the call never has a failure edge. -/
theorem lift_bif0_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_named_call s input a 9#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r mfa else (Steps.refl good)
  obtain ⟨m, f⟩ := mfa
  reduce_at run
  obtain ⟨⟨d, s1⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := new_val_steps s _ good _ newRun
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.trans (emit_f0 s1 _ (by trivial) first.1 s2 emitRun)
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r1, s3⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have third := second.trans (write_steps s2 input _ d idx second.1 _ writeRun)
  try_ok r1 _u else third
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact third

/-! ## The `emits` field -/

theorem emit_bif {code : U16} (mem : code ∈ namedBifOps) : EmitOk ⟨code.val, labelFailShape⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have hasFail : ∃ l, (alloc.vec.Vec.deref ins.args).val[0]? = some (.Label l) := by
    rw [BeamcProofs.Ssa.deref_val]
    exact shape
  have call := lift_named_bif_steps s input (alloc.vec.Vec.deref ins.args) idx mem hasFail good noHandler
  simp only [namedBifOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := call _ callRun
    forward_state <;> exact step.lifted

theorem emit_bif0 {operands : beam.BeamInstr → Prop} : EmitOk ⟨9, operands⟩ := by
  emit_start
  have h : ins.opcode = 9#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_bif0_steps s input _ idx good _ callRun
  forward_state <;> exact step.lifted

/-- The checked shape of a BIF instruction with operands is a label fail operand. -/
theorem wideShape_bif {code : U16} (mem : code ∈ namedBifOps) : wideShape code.val = labelFailShape := by
  simp only [namedBifOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wideShape, bifOpcodes]

theorem emit_bif_wide {code : U16} (mem : code ∈ namedBifOps) : EmitOk ⟨code.val, wideShape code.val⟩ := by
  rw [wideShape_bif mem]
  exact emit_bif mem

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
