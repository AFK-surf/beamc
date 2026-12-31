import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftAdmitWide
import BeamcProofs.Opt.Extracted.LiftControl

/-! The lifter's emitters on the tuple, list and type-test opcodes: every row is an F0 row whatever
the operands are, so `EmitOk` holds for any operand shape. `LiftF0EmitFlow.lean` has the comparisons,
`trim` and the error opcodes, and collects both (`emits_wide`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit

variable {direct made : ssa.FuncId → Nat → Prop}

set_option hygiene false in
/-- The `?` after a call whose result is `r`: the error exit is closed by `out`, and the run goes on
with the value `v`. -/
scoped macro "try_ok " r:ident v:ident " else " out:term : tactic => `(tactic| (
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases $r:ident with $v:ident | _
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  all_goals obtain rfl := Result.ok_injective cfRun
  all_goals reduce_at run
  on_goal 2 =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact $out))

/-! ## `send` (`lift_receive`) -/

/-- **`send` (20)** with no handler open: the row `Send` on the open row, a fresh result value, the X registers
dropped. -/
theorem lift_send_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_receive s input a 20#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_receive at run
  reduce_at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r pid else (Steps.refl good)
  obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r1 msg else (Steps.refl good)
  rw [exc_edge_empty s input idx noHandler, bind_ok] at run
  obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
  obtain rfl := Result.ok_injective cf2Run
  reduce_at run
  obtain ⟨⟨d, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := new_val_steps s _ good _ valRun
  obtain ⟨s2, sendRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [ssa.lift.send_instr, bind_ok] at sendRun
  have second := first.trans (emit_f0 s1 _ (by trivial) first.1 _ sendRun)
  obtain ⟨s3, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
  obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨?_, ?_, ?_⟩
  · rw [clobShape]
    exact second.1
  · rw [clobShape]
    exact second.2.1
  · rw [clobShape]
    exact second.2.2

theorem emit_send {operands : beam.BeamInstr → Prop} : EmitOk ⟨20, operands⟩ := by
  emit_start
  have h : ins.opcode = 20#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, sendRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_send_f0 s input _ idx good noHandler _ sendRun
  forward_state <;> exact step.lifted

/-! ## List and tuple opcodes (`lift_data`) -/

/-- `get_list` (65), `get_tuple_element` (66), `put_list` (69), `get_tl` (163) and `put_tuple2`
(164): the operands read, fresh values, the cell or tuple rows and the writes. -/
theorem lift_data_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (opIs : op = 65#u16 ∨ op = 66#u16 ∨ op = 69#u16 ∨ op = 163#u16 ∨ op = 164#u16)
    (good : Good direct made avoid rows s) :
    Post (FnLift.lift_data s input a op idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_data at run
  rcases opIs with rfl | rfl | rfl | rfl | rfl
  · -- get_list
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    try_ok r val else first
    obtain ⟨⟨hd, s2⟩, headRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (new_val_steps s1 _ first.1 _ headRun)
    obtain ⟨⟨tl, s3⟩, tailRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (new_val_steps s2 _ second.1 _ tailRun)
    obtain ⟨s4, consRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (emit_f0 s3 _ (by trivial) third.1 s4 consRun)
    obtain ⟨s5, restRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fifth := fourth.trans (emit_f0 s4 _ (by trivial) fourth.1 s5 restRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s6⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have sixth := fifth.trans (write_steps s5 input _ hd idx fifth.1 _ writeRun)
    try_ok r1 _u else sixth
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r2, s7⟩, writeRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    have seventh := sixth.trans (write_steps s6 input _ tl idx sixth.1 _ writeRun1)
    try_ok r2 _u1 else seventh
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact seventh
  · -- get_tuple_element
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    try_ok r val else first
    obtain ⟨⟨d, s2⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (new_val_steps s1 _ first.1 _ newRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective siRun
    obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (emit_f0 s2 _ (by trivial) second.1 s3 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (write_steps s3 input _ d idx third.1 _ writeRun)
    try_ok r1 _u else fourth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fourth
  · -- put_list
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    try_ok r val else first
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s2⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (read_steps s1 input _ idx first.1 _ readRun1)
    try_ok r1 val1 else second
    obtain ⟨⟨d, s3⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (new_val_steps s2 _ second.1 _ newRun)
    obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (emit_f0 s3 _ (by trivial) third.1 s4 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r2, s5⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fifth := fourth.trans (write_steps s4 input _ d idx fourth.1 _ writeRun)
    try_ok r2 _u else fifth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fifth
  · -- get_tl
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    try_ok r val else first
    obtain ⟨⟨d, s2⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (new_val_steps s1 _ first.1 _ newRun)
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have siEq : si = .ConsTail d val := by
      simp [ssa.lift.cons_element_instr, beam.opcodes.OP_GET_HD] at siRun
      exact siRun.symm
    subst siEq
    obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (emit_f0 s2 _ (by trivial) second.1 s3 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (write_steps s3 input _ d idx third.1 _ writeRun)
    try_ok r1 _u else fourth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fourth
  · -- put_tuple2
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_list_steps s input _ idx good _ readRun
    try_ok r elems else first
    obtain ⟨⟨d, s2⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (new_val_steps s1 _ first.1 _ newRun)
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective siRun
    obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (emit_f0 s2 _ (by trivial) second.1 s3 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (write_steps s3 input _ d idx third.1 _ writeRun)
    try_ok r1 _u else fourth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fourth

/-! ## Tests (`lift_guard`) -/

/-- `test`: a fresh `Bool`, the test row and `branch_on`. -/
theorem test_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (lab : U32) (at' : Usize) (prim : LiftF0Compact.F0Prim op)
    (good : Good direct made avoid rows s) :
    Post (FnLift.test s input op args lab at') (fun out => Lifted direct made avoid rows s out.2) := by
  intro out run
  unfold FnLift.test at run
  obtain ⟨⟨c, s3⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d, s1⟩, newRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  have first := new_val_steps s _ good _ newRun
  obtain ⟨si, siRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨dsts, rfl, _⟩ := BeamcProofs.Opt.Extracted.LiftControl.result_primitive_spec siRun
  obtain ⟨s2, emitRun, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  have second := first.trans (emit_f0 s1 _ (by exact prim) first.1 s2 emitRun)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective primRun)
  exact second.then_lifted (branch_on_f0 _ input _ lab at' second.1 _ run)

/-- The one-operand type tests `is_integer` … `is_bitstr`. -/
def typeTestOps : List U16 :=
  [45#u16, 46#u16, 47#u16, 48#u16, 49#u16, 50#u16, 51#u16, 52#u16, 53#u16, 55#u16, 56#u16, 57#u16,
    77#u16, 114#u16, 129#u16, 156#u16]

theorem lift_type_test_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (mem : op ∈ typeTestOps) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  simp only [typeTestOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨tt, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    try_ok r val else first.lifted
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s2⟩, testRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.then_lifted (test_f0 s1 input _ _ _ idx (by trivial) first.1 _ testRun)
    try_ok r1 _u else second
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact second

theorem lift_test_arity_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a 58#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input _ idx good _ readRun
  try_ok r val else first.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r1, s2⟩, testRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.then_lifted (test_f0 s1 input _ _ _ idx (by trivial) first.1 _ testRun)
  try_ok r1 _u else second
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact second

theorem lift_tagged_tuple_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a 159#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input _ idx good _ readRun
  try_ok r val else first.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨tag, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok tag atom else first.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r1, s2⟩, testRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.then_lifted (test_f0 s1 input _ _ _ idx (by trivial) first.1 _ testRun)
  try_ok r1 _u else second
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact second

/-! ## The `emits` field, for any operand shape -/

theorem emit_data {code : U16} {operands : beam.BeamInstr → Prop}
    (opIs : code = 65#u16 ∨ code = 66#u16 ∨ code = 69#u16 ∨ code = 163#u16 ∨ code = 164#u16) :
    EmitOk ⟨code.val, operands⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have data := lift_data_steps s input (alloc.vec.Vec.deref ins.args) idx opIs good
  rcases opIs with rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, dataRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := data _ dataRun
    forward_state <;> exact step.lifted

theorem emit_typeTest {code : U16} {operands : beam.BeamInstr → Prop} (mem : code ∈ typeTestOps) :
    EmitOk ⟨code.val, operands⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have test := lift_type_test_f0 s input (alloc.vec.Vec.deref ins.args) idx mem good
  simp only [typeTestOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := test _ guardRun
    forward_state <;> exact step

theorem emit_testArity {operands : beam.BeamInstr → Prop} : EmitOk ⟨58, operands⟩ := by
  emit_start
  have h : ins.opcode = 58#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_test_arity_f0 s input _ idx good _ guardRun
  forward_state <;> exact step

theorem emit_isTaggedTuple {operands : beam.BeamInstr → Prop} : EmitOk ⟨159, operands⟩ := by
  emit_start
  have h : ins.opcode = 159#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_tagged_tuple_f0 s input _ idx good _ guardRun
  forward_state <;> exact step

theorem lift_function_arity_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a 115#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨v, s1⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input _ idx good _ readRun1
  try_ok v val1 else first.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨ar, s2⟩, readRun2, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.trans (read_steps s1 input _ idx first.1 _ readRun2)
  try_ok ar val2 else second.lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r1, s3⟩, testRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have third := second.then_lifted (test_f0 s2 input _ _ _ idx (by trivial) second.1 _ testRun)
  try_ok r1 _u else third
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact third

theorem emit_isFunction2 {operands : beam.BeamInstr → Prop} : EmitOk ⟨115, operands⟩ := by
  emit_start
  have h : ins.opcode = 115#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_function_arity_f0 s input _ idx good _ guardRun
  forward_state <;> exact step

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
