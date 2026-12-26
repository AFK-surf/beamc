import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftAdmitWide
import BeamcProofs.Opt.Extracted.LiftControl

/-! The lifter's emitters on the tuple, list and type-test opcodes: every row is an F0 row whatever
the operands are, so `EmitOk` holds for any operand shape (`emits_wide`). With the admission table's
cases (`emits_all`) this is the dispatcher on every instruction the certified build accepts
(`lift_instr_f0`). -/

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
    77#u16, 114#u16, 129#u16]

theorem lift_type_test_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (mem : op ∈ typeTestOps) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  simp only [typeTestOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

/-- **The `emits` field of every data and test opcode.** -/
theorem emits_wide : ∀ op ∈ wideOps, EmitOk ⟨op.val, wideShape op.val⟩ := by
  intro op mem
  simp only [wideOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 15 exact emit_typeTest (by simp [typeTestOps])
  · rw [show (58#u16 : U16).val = 58 by simp]; exact emit_testArity
  · rw [show (159#u16 : U16).val = 159 by simp]; exact emit_isTaggedTuple
  · exact emit_data (.inl rfl)
  · exact emit_data (.inr (.inl rfl))
  · exact emit_data (.inr (.inr (.inl rfl)))
  · rw [show (162#u16 : U16).val = 162 by simp]; exact emit_getHd
  · exact emit_data (.inr (.inr (.inr (.inl rfl))))
  · exact emit_data (.inr (.inr (.inr (.inr rfl))))

/-- One accepted instruction keeps the rows good and the frame. A raise may be in any
block (`F0TermOk`), so `raiseAt` is not needed by any opcode. -/
theorem lift_instr_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (idx b : Usize)
    (code : ∀ ins ∈ input.m.code.val, Certified ins) (calls : CallsDirect direct made input)
    (good : Good direct made avoid rows s) (noHandler : s.hstack.val = [])
    (raiseAt : ∀ ins, input.m.code.val[idx.val]? = some ins → ins.opcode = 2#u16 →
      ∀ c, s.cur = some c → c.val = avoid) :
    Post (FnLift.lift_instr s input idx b) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  have run' := run
  unfold FnLift.lift_instr at run'
  obtain ⟨ins, indexed, _⟩ := (bind_eq_ok _ _ _).mp run'
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have atIdx : input.m.code.val[idx.val]? = some ins := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  rcases code ins (insEq ▸ List.getElem_mem inside) with ⟨spec, mem, op, shape, _⟩ | ⟨mem, shape⟩
  · exact emits_all spec mem s input idx b ins atIdx op shape calls good noHandler (raiseAt ins atIdx) _ run
  · exact emits_wide _ mem s input idx b ins atIdx rfl shape calls good noHandler (raiseAt ins atIdx) _ run

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
