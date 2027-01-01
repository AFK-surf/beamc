import BeamcProofs.Sim.BeamToSsa.LiftF0EmitMap

/-! The lifter's emitters on the comparisons, `trim` and the opcodes that raise `error`: every row is
an F0 row whatever the operands are, so `EmitOk` holds for any operand shape. With the tuple, list
and type-test opcodes (`LiftF0EmitData.lean`) and the BIF instructions (`LiftF0EmitBif.lean`), the
map instructions (`LiftF0EmitMap.lean`), the remote calls and `swap` (`LiftF0Emit.lean`) and `apply_last` this is
`emits_wide`, and with the admission table's cases (`emits_all`) the dispatcher on every instruction
the certified build accepts (`lift_instr_f0`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOk RowsOk)
open BeamcProofs.Sim.BeamToSsa.LiftAdmit

variable {direct made : ssa.FuncId → Nat → Prop}

/-! ## Comparisons (39–44, `lift_guard`) -/

def compareOps : List U16 := [39#u16, 40#u16, 41#u16, 42#u16, 43#u16, 44#u16]

/-- Two reads, a `Bool` comparison row and `branch_on`. -/
theorem lift_compare_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (mem : op ∈ compareOps) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  simp only [compareOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨cop, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := read_steps s input _ idx good _ readRun
    try_ok r x else first.lifted
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s2⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (read_steps s1 input _ idx first.1 _ readRun1)
    try_ok r1 y else second.lifted
    obtain ⟨⟨cond, s3⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (new_val_steps s2 _ second.1 _ newRun)
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨dsts, args, rfl, _, _⟩ := BeamcProofs.Opt.Extracted.LiftCompare.comparison_emission siRun
    obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (emit_f0 s3 _ (by trivial) third.1 s4 emitRun)
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r2, s5⟩, branchRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fifth := fourth.then_lifted (branch_on_f0 s4 input _ _ idx fourth.1 _ branchRun)
    try_ok r2 _u else fifth
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact fifth

/-! ## `trim` (136, `lift_stack`) -/

/-- `apply_hstack` changes only the handler stack. -/
theorem apply_hstack_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (idx : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.apply_hstack s input idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.apply_hstack at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨fits, st1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fits
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `trim` renames the Y registers and appends no row. -/
theorem lift_trim_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_stack s input a 136#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_stack at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have moved : Steps direct made avoid rows s { s with regs := regs } :=
    ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := moved.trans (apply_hstack_steps _ input idx moved.1 _ stackRun)
  try_ok r _u else step
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact step

/-! ## Opcodes that raise `error` (72, 73, 74, 180, `lift_exception`) -/

/-- `raise_error` with no handler open closes the open row with `Raise EXC_ERROR`. -/
theorem raise_error_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (reason : ssa.ValId) (idx : Usize)
    (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.raise_error s input reason idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.raise_error at run
  rw [exc_edge_empty s input idx noHandler, bind_ok] at run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  obtain rfl := Result.ok_injective cfRun
  reduce_at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  unfold ssa.lift.finish_raise at finRun
  obtain ⟨goodOut, closed⟩ := close_steps good _ (fun _ _ => by exact rfl) finRun
  exact ⟨goodOut, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩

/-- `raise_tagged`: read the value, build `{Tag, Value}` and raise it. -/
theorem raise_tagged_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (tag : U32) (a : beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.raise_tagged s input tag a idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.raise_tagged at run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input a idx good _ readRun
  have stack1 : s1.hstack = s.hstack := LiftStackFields.Worker.read s input a idx _ readRun
  try_ok r val else first.lifted
  obtain ⟨⟨t, s2⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have second := first.trans (const_atom_g_f0 s1 tag first.1 _ atomRun)
  have stack2 : s2.hstack = s1.hstack := LiftStackFields.Worker.const_atom_g s1 tag _ atomRun
  obtain ⟨⟨d, s3⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have third := second.trans (new_val_steps s2 _ second.1 _ newRun)
  have stack3 : s3.hstack = s2.hstack := LiftStackFields.Worker.new_val s2 _ _ newRun
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have fourth := third.trans (emit_f0 s3 _ (by trivial) third.1 s4 emitRun)
  have stack4 : s4.hstack = s3.hstack := LiftStackFields.Worker.emit s3 _ _ emitRun
  exact fourth.then_lifted (raise_error_f0 s4 input d idx fourth.1
    (by rw [stack4, stack3, stack2, stack1]; exact noHandler) _ run)

/-- `badmatch` (72), `case_end` (74), `try_case_end` (107) and `badrecord` (180). -/
theorem lift_tagged_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (opIs : op = 72#u16 ∨ op = 74#u16 ∨ op = 107#u16 ∨ op = 180#u16)
    (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_exception s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_exception at run
  rcases opIs with rfl | rfl | rfl | rfl
  · reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := raise_tagged_f0 s input _ _ idx good noHandler _ raiseRun
    try_ok r _u else step
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step
  · reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := raise_tagged_f0 s input _ _ idx good noHandler _ raiseRun
    try_ok r _u else step
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step
  · reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := raise_tagged_f0 s input _ _ idx good noHandler _ raiseRun
    try_ok r _u else step
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step
  · reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := raise_tagged_f0 s input _ _ idx good noHandler _ raiseRun
    try_ok r _u else step
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step

/-- `if_end` (73). -/
theorem lift_ifEnd_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_exception s input a 73#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_exception at run
  reduce_at run
  obtain ⟨⟨t, s1⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := const_atom_g_f0 s _ good _ atomRun
  have stack1 : s1.hstack = s.hstack := LiftStackFields.Worker.const_atom_g s _ _ atomRun
  obtain ⟨⟨r, s2⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := first.then_lifted (raise_error_f0 s1 input t idx first.1 (by rw [stack1]; exact noHandler) _ raiseRun)
  try_ok r _u else step
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact step

/-! ## The `emits` field, for any operand shape -/

theorem emit_compare {code : U16} {operands : beam.BeamInstr → Prop} (mem : code ∈ compareOps) :
    EmitOk ⟨code.val, operands⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have test := lift_compare_f0 s input (alloc.vec.Vec.deref ins.args) idx mem good
  simp only [compareOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := test _ guardRun
    forward_state <;> exact step

theorem emit_trim {operands : beam.BeamInstr → Prop} : EmitOk ⟨136, operands⟩ := by
  emit_start
  have h : ins.opcode = 136#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_trim_steps s input _ idx good _ stackRun
  forward_state <;> exact step.lifted

theorem emit_tagged {code : U16} {operands : beam.BeamInstr → Prop}
    (opIs : code = 72#u16 ∨ code = 74#u16 ∨ code = 107#u16 ∨ code = 180#u16) : EmitOk ⟨code.val, operands⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have raised := lift_tagged_f0 s input (alloc.vec.Vec.deref ins.args) idx opIs good noHandler
  rcases opIs with rfl | rfl | rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := raised _ raiseRun
    forward_state <;> exact step

theorem emit_ifEnd {operands : beam.BeamInstr → Prop} : EmitOk ⟨73, operands⟩ := by
  emit_start
  have h : ins.opcode = 73#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, raiseRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_ifEnd_f0 s input _ idx good noHandler _ raiseRun
  forward_state <;> exact step

/-! ## `apply` (112, `lift_apply_or_make_fun`) -/

/-- `apply` reads its arguments, the module and the function, emits `CallApply` with no exception
edge when no handler is open, clobbers X and stores the result in `x0`. -/
theorem lift_apply_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_apply_or_make_fun s input a 112#u16 idx)
      (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_apply_or_make_fun at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r vals else (Steps.refl good).lifted
  obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r1 modV else (Steps.refl good).lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r2, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r2 funV else (Steps.refl good).lifted
  rw [exc_edge_empty s input idx noHandler, bind_ok] at run
  obtain ⟨cf3, cf3Run, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf3Run
  obtain rfl := Result.ok_injective cf3Run
  reduce_at run
  obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := new_val_steps s _ good _ valRun
  obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have steps := first.trans (emit_f0 s2 _ (by trivial) first.1 _ emitRun)
  obtain ⟨s4, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
  obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨?_, ?_, .inr (.inl ?_)⟩
  · rw [clobShape]
    exact steps.1
  · rw [clobShape]
    exact steps.2.1
  · rw [clobShape]
    exact steps.2.2

theorem emit_apply {operands : beam.BeamInstr → Prop} : EmitOk ⟨112, operands⟩ := by
  emit_start
  have h : ins.opcode = 112#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, applyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_apply_f0 s input _ idx good noHandler _ applyRun
  forward_state <;> exact step

/-! ## `apply_last` (113, `lift_apply_or_make_fun`) -/

/-- `apply_last` reads its arguments, the module and the function and closes the open row with
`TailCallApply`; under an open handler it is refused. -/
theorem lift_apply_last_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_apply_or_make_fun s input a 113#u16 idx)
      (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_apply_or_make_fun at run
  reduce_at run
  obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases empty
  · reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
  simp only [↓reduceIte] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r vals else (Steps.refl good).lifted
  obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r1 modV else (Steps.refl good).lifted
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r2, _, run⟩ := (bind_eq_ok _ _ _).mp run
  try_ok r2 funV else (Steps.refl good).lifted
  obtain ⟨s1, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨goodOut, frame, closed, _⟩ := terminate_good_emit s _ good (fun _ _ => by trivial) _ termRun
  exact ⟨goodOut, frame, .inl closed⟩

theorem emit_applyLast {operands : beam.BeamInstr → Prop} : EmitOk ⟨113, operands⟩ := by
  emit_start
  have h : ins.opcode = 113#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, applyRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_apply_last_f0 s input _ idx good _ applyRun
  forward_state <;> exact step

/-! ## `try` (104), `try_end` (105), `try_case` (106), `raise` (108) -/

private theorem clear_reg_steps {avoid rows : Nat} {s s1 : FnLift} {o : Option U32}
    (good : Good direct made avoid rows s)
    (h : (match o with
      | none => ok s
      | some r => do
        let i ← lift (UScalar.cast .Usize r)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option ssa.ValId)) s.regs i
        ok { s with regs := index_mut_back none }) = ok s1) :
    Steps direct made avoid rows s s1 := by
  cases o with
  | none =>
    obtain rfl := Result.ok_injective h
    exact Steps.refl good
  | some r =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, back⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl := Result.ok_injective h
    exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem clobber_x_steps {avoid rows : Nat} (s : FnLift) (good : Good direct made avoid rows s) :
    Post (FnLift.clobber_x s) (fun s' => Steps direct made avoid rows s s') := by
  intro s' run
  obtain ⟨h, _⟩ := LiftFrame.clobber_x_fields run
  rw [h]
  exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem lift_try_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (opIs : op = 104#u16 ∨ op = 105#u16)
    (good : Good direct made avoid rows s) :
    Post (FnLift.lift_exception s input a op idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_exception at run
  rcases opIs with rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s1, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step1 := clear_reg_steps good clearRun
    obtain ⟨⟨r, s2⟩, hsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step2 := step1.trans (apply_hstack_steps s1 input idx step1.1 _ hsRun)
    try_ok r _u else step2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step2

theorem emit_try {code : U16} {operands : beam.BeamInstr → Prop}
    (opIs : code = 104#u16 ∨ code = 105#u16) : EmitOk ⟨code.val, operands⟩ := by
  emit_start
  have h : ins.opcode = code := UScalar.eq_of_val_eq op
  rw [h] at run
  have st := lift_try_steps s input (alloc.vec.Vec.deref ins.args) idx opIs good
  rcases opIs with rfl | rfl
  all_goals
    reduce_at run
    obtain ⟨⟨r, s1⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := st _ excRun
    forward_state <;> exact step.lifted

theorem lift_tryCase_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_exception s input a 106#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_exception at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s1, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step1 := clear_reg_steps good clearRun
  obtain ⟨⟨r, s2⟩, hsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step2 := step1.trans (apply_hstack_steps s1 input idx step1.1 _ hsRun)
  try_ok r _u else step2
  obtain ⟨⟨c, s3⟩, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨rsn, s4⟩, rsnRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨st, s5⟩, stRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have sc := step2.trans (new_val_steps s2 .Term step2.1 _ cRun)
  have sr := sc.trans (new_val_steps s3 .Term sc.1 _ rsnRun)
  have ss := sr.trans (new_val_steps s4 .Term sr.1 _ stRun)
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have siShape : F0Emit direct made si := by
    unfold ssa.lift.get_exception_instr at siRun
    obtain ⟨_, _, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
    obtain ⟨_, _, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
    obtain ⟨_, _, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
    obtain rfl := Result.ok_injective siRun
    simp [F0Emit, LiftF0Compact.F0Prim]
  obtain ⟨s6, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have se := ss.trans (emit_f0 s5 si siShape ss.1 _ emitRun)
  obtain ⟨s7, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have scl := se.trans (clobber_x_steps s6 se.1 _ clobRun)
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact scl.trans ⟨scl.1, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem emit_tryCase {operands : beam.BeamInstr → Prop} : EmitOk ⟨106, operands⟩ := by
  emit_start
  have h : ins.opcode = 106#u16 := UScalar.eq_of_val_eq op
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, excRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_tryCase_steps s input _ idx good _ excRun
  forward_state <;> exact step.lifted

theorem emit_raise {operands : beam.BeamInstr → Prop} : EmitOk ⟨108, operands⟩ := by
  emit_start
  have h : ins.opcode = 108#u16 := UScalar.eq_of_val_eq op
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Lifted direct made avoid rows s s1 := by
    unfold FnLift.lift_runtime at rtRun
    reduce_at rtRun
    obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨⟨r1, s2⟩, rd1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have st1 := read_steps s input _ idx good _ rd1
    have stack1 : s2.hstack = s.hstack := LiftStackFields.Worker.read s input _ idx _ rd1
    obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      obtain rfl := Result.ok_injective hcf1
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      exact st1.lifted
    | Ok tr =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      obtain rfl := Result.ok_injective hcf1
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨⟨r2, s3⟩, rd2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st2 := st1.trans (read_steps s2 input _ idx st1.1 _ rd2)
      have stack2 : s3.hstack = s2.hstack := LiftStackFields.Worker.read s2 input _ idx _ rd2
      obtain ⟨cf2, hcf2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        obtain rfl := Result.ok_injective hcf2
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st2.lifted
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        obtain rfl := Result.ok_injective hcf2
        have hExc := exc_edge_empty s3 input idx (by rw [stack2, stack1]; exact noHandler)
        rw [hExc] at rtRun
        simp only [bind_ok] at rtRun
        obtain ⟨cf3, hcf3, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
        obtain rfl := Result.ok_injective hcf3
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨s4, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        have sp : Steps direct made avoid rows s3 s4 := by
          unfold FnLift.prim0 at pRun
          obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
          simp only [ssa.lift.effect_primitive] at siRun
          obtain rfl := Result.ok_injective siRun
          exact emit_f0 s3 _ (by simp [F0Emit, LiftF0Compact.F0Prim]) st2.1 _ pRun
        obtain ⟨s5, tRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        obtain ⟨goodOut, frame, closed, _⟩ := terminate_good_emit s4 _ (st2.trans sp).1 (fun _ _ => by trivial) _ tRun
        exact ⟨goodOut, (st2.2.1.trans sp.2.1).trans frame, .inl closed⟩
  forward_state <;> exact step

/-! ## Every accepted instruction -/

theorem emit_recv_empty {opc : U16} (is : opc = 21#u16 ∨ opc = 22#u16)
    {operands : beam.BeamInstr → Prop} : EmitOk ⟨opc.val, operands⟩ := by
  emit_start
  have h : ins.opcode = opc := UScalar.eq_of_val_eq op
  rcases is with rfl | rfl
  · rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_receive at rtRun
      reduce_at rtRun
      obtain ⟨s2, em, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      exact (emit_f0 s _ (by simp [F0Emit]) good s2 em).lifted
    forward_state <;> exact step
  · rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_receive at rtRun
      reduce_at rtRun
      obtain ⟨s2, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      unfold FnLift.prim0 at pRun
      obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
      simp only [ssa.lift.effect_primitive] at siRun
      obtain rfl := Result.ok_injective siRun
      exact (emit_f0 s _ (by simp [F0Emit, LiftF0Compact.F0Prim]) good s2 pRun).lifted
    forward_state <;> exact step

theorem emit_loopRec {operands : beam.BeamInstr → Prop} : EmitOk ⟨23, operands⟩ := by
  emit_start
  have h : ins.opcode = 23#u16 := UScalar.eq_of_val_eq op
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Lifted direct made avoid rows s s1 := by
    unfold FnLift.lift_receive at rtRun
    reduce_at rtRun
    obtain ⟨⟨msg, s2⟩, nv1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have st1 := new_val_steps s _ good _ nv1
    obtain ⟨⟨has, s3⟩, nv2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have st2 := st1.trans (new_val_steps s2 _ st1.1 _ nv2)
    obtain ⟨si, siRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨s4, em, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have siOk : F0Emit direct made si := by
      unfold ssa.lift.receive_peek_instr at siRun
      obtain rfl := Result.ok_injective siRun
      simp [F0Emit]
    have st3 := st2.trans (emit_f0 s3 si siOk st2.1 s4 em)
    obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨l, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨⟨rb, s5⟩, brRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have st4' := branch_on_f0 s4 input _ l idx st3.1 _ brRun
    have st4 : Lifted direct made avoid rows s s5 :=
      ⟨st4'.1, st3.2.1.trans st4'.2.1, by
        rcases st4'.2.2 with h1 | h2 | h3
        · exact .inl h1
        · exact .inr (.inl (h2.trans st3.2.2))
        · exact .inr (.inr h3)⟩
    obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    cases rb with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      obtain rfl := Result.ok_injective hcf1
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      exact st4
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      obtain rfl := Result.ok_injective hcf1
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨⟨rw', s6⟩, wRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st5' := write_steps s5 input _ _ idx st4.1 _ wRun
      have hblk : s6.blocks = s5.blocks := by
        unfold FnLift.write at wRun
        obtain ⟨o, _, wRun⟩ := (bind_eq_ok _ _ _).mp wRun
        cases o with
        | none =>
          obtain ⟨_, _, wRun⟩ := (bind_eq_ok _ _ _).mp wRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective wRun)
          rfl
        | some r =>
          simp only [lift, bind_ok] at wRun
          obtain ⟨_, _, wRun⟩ := (bind_eq_ok _ _ _).mp wRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective wRun)
          rfl
      have st5 : Lifted direct made avoid rows s s6 :=
        ⟨st5'.1, st4.2.1.trans st5'.2.1, by
          have hc : s6.cur = s5.cur := st5'.2.2
          rw [hc, hblk]
          rcases st4.2.2 with h1 | h2 | ⟨c, hc', hlt⟩
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr ⟨c, hc', hlt⟩)⟩
      obtain ⟨cf2, hcf2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases rw' with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        obtain rfl := Result.ok_injective hcf2
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st5
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
        obtain rfl := Result.ok_injective hcf2
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st5
  forward_state <;> exact step

theorem emit_loopRecEnd {operands : beam.BeamInstr → Prop} : EmitOk ⟨24, operands⟩ := by
  emit_start
  have h : ins.opcode = 24#u16 := UScalar.eq_of_val_eq op
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Lifted direct made avoid rows s s1 := by
    unfold FnLift.lift_receive at rtRun
    reduce_at rtRun
    obtain ⟨s2, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have st1 : Steps direct made avoid rows s s2 := by
      unfold FnLift.prim0 at pRun
      obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
      simp only [ssa.lift.effect_primitive] at siRun
      obtain rfl := Result.ok_injective siRun
      exact emit_f0 s _ (by simp [F0Emit, LiftF0Compact.F0Prim]) good s2 pRun
    obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨l, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨rt', tRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨cf, hcf, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    cases rt' with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      exact st1.lifted
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨s4, termRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      obtain ⟨goodOut, frame, closed, _⟩ := terminate_good_emit s2 _ st1.1 (fun _ _ => by trivial) _ termRun
      exact ⟨goodOut, st1.2.1.trans frame, .inl closed⟩
  forward_state <;> exact step

theorem emit_wait {operands : beam.BeamInstr → Prop} : EmitOk ⟨25, operands⟩ := by
  emit_start
  have h : ins.opcode = 25#u16 := UScalar.eq_of_val_eq op
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Lifted direct made avoid rows s s1 := by
    unfold FnLift.lift_receive at rtRun
    reduce_at rtRun
    obtain ⟨si, siRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨s2, em, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have siOk : F0Emit direct made si := by
      unfold ssa.lift.receive_wait_instr at siRun
      obtain rfl := Result.ok_injective siRun
      simp [F0Emit]
    have st1 := emit_f0 s si siOk good s2 em
    obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨l, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨rt', tRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨cf, hcf, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    cases rt' with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      exact st1.lifted
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨s4, termRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      obtain ⟨goodOut, frame, closed, _⟩ := terminate_good_emit s2 _ st1.1 (fun _ _ => by trivial) _ termRun
      exact ⟨goodOut, st1.2.1.trans frame, .inl closed⟩
  forward_state <;> exact step

theorem emit_waitTimeout {operands : beam.BeamInstr → Prop} : EmitOk ⟨26, operands⟩ := by
  emit_start
  have h : ins.opcode = 26#u16 := UScalar.eq_of_val_eq op
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Lifted direct made avoid rows s s1 := by
    unfold FnLift.lift_receive at rtRun
    reduce_at rtRun
    obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    obtain ⟨⟨r1, s2⟩, rd1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    have st1 := read_steps s input _ idx good _ rd1
    have stack1 : s2.hstack = s.hstack := LiftStackFields.Worker.read s input _ idx _ rd1
    obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      obtain rfl := Result.ok_injective hcf1
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
      exact st1.lifted
    | Ok tv =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      obtain rfl := Result.ok_injective hcf1
      have hExc := exc_edge_empty s2 input idx (by rw [stack1]; exact noHandler)
      rw [hExc] at rtRun
      simp only [bind_ok] at rtRun
      obtain ⟨cf2, hcf2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
      obtain rfl := Result.ok_injective hcf2
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨s3, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st2 : Steps direct made avoid rows s s3 := by
        refine st1.trans ?_
        unfold FnLift.prim0 at pRun
        obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
        simp only [ssa.lift.effect_primitive] at siRun
        obtain rfl := Result.ok_injective siRun
        exact emit_f0 s2 _ (by simp [F0Emit, LiftF0Compact.F0Prim]) st1.1 s3 pRun
      obtain ⟨⟨cont, s4⟩, nbRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have nbPair := new_block_good s3 st2.1 _ nbRun
      have st3 := st2.trans nbPair.1
      obtain ⟨si, siRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨s5, em, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have siOk : F0Emit direct made si := by
        unfold ssa.lift.receive_wait_instr at siRun
        obtain rfl := Result.ok_injective siRun
        simp [F0Emit]
      have st4 := st3.trans (emit_f0 s4 si siOk st3.1 s5 em)
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨l, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨rt', tRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨cf3, hcf3, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases rt' with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
        obtain rfl := Result.ok_injective hcf3
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st4.lifted
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
        obtain rfl := Result.ok_injective hcf3
        obtain ⟨s7, termRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        obtain ⟨goodOut, frame, _, e7⟩ := terminate_good_emit s5 _ st4.1 (fun _ _ => by trivial) _ termRun
        have contLe : cont.val ≤ s3.blocks.val.length := new_block_id_le s3 _ nbRun
        have grown : s4.blocks.val.length = s3.blocks.val.length + 1 := by
          have appended := nbPair.2
          dsimp only at appended
          rw [appended, List.length_append, List.length_singleton]
        have hlen_em : s4.blocks.val.length = s5.blocks.val.length := by
          unfold FnLift.emit at em
          split at em
          · obtain rfl := Result.ok_injective em; rfl
          · simp only [lift, bind_ok] at em
            obtain ⟨⟨sb, back⟩, idxRun, em⟩ := (bind_eq_ok _ _ _).mp em
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
            obtain ⟨_, _, em⟩ := (bind_eq_ok _ _ _).mp em
            obtain rfl := Result.ok_injective em
            simp [alloc.vec.Vec.set_val_eq]
        refine ⟨goodOut, st4.2.1.trans frame, .inr (.inr ⟨cont, rfl, ?_⟩)⟩
        show cont.val < s7.blocks.val.length
        omega
  forward_state <;> exact step

theorem emit_recvMarker {opc : U16} (is : opc = 173#u16 ∨ opc = 174#u16 ∨ opc = 175#u16 ∨ opc = 176#u16)
    {operands : beam.BeamInstr → Prop} : EmitOk ⟨opc.val, operands⟩ := by
  emit_start
  have h : ins.opcode = opc := UScalar.eq_of_val_eq op
  rcases is with rfl | rfl | rfl | rfl
  · rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_runtime at rtRun
      reduce_at rtRun
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨⟨r1, s2⟩, rd1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st1 := read_steps s input _ idx good _ rd1
      obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st1.lifted
      | Ok mk =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨⟨r2, s3⟩, rd2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        have st2 := st1.trans (read_steps s2 input _ idx st1.1 _ rd2)
        obtain ⟨cf2, hcf2, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
          exact st2.lifted
        | Ok rv =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
          obtain ⟨s4, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
          unfold FnLift.prim0 at pRun
          obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
          simp only [ssa.lift.effect_primitive] at siRun
          obtain rfl := Result.ok_injective siRun
          exact (st2.trans (emit_f0 s3 _ (by simp [F0Emit, LiftF0Compact.F0Prim]) st2.1 s4 pRun)).lifted
    forward_state <;> exact step
  · rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_runtime at rtRun
      reduce_at rtRun
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨⟨r1, s2⟩, rd1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st1 := read_steps s input _ idx good _ rd1
      obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st1.lifted
      | Ok rv =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨arr, harr, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        dsimp only at rtRun
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨s3, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        unfold FnLift.prim0 at pRun
        obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
        simp only [ssa.lift.effect_primitive] at siRun
        obtain rfl := Result.ok_injective siRun
        have hop : arr = .RecvMarkerUse ∨ arr = .RecvMarkerClear := by
          split at harr <;> first | exact .inl (Result.ok_injective harr).symm | exact .inr (Result.ok_injective harr).symm
        exact (st1.trans (emit_f0 s2 _ (by rcases hop with rfl | rfl <;> simp [F0Emit, LiftF0Compact.F0Prim]) st1.1 s3 pRun)).lifted
    forward_state <;> exact step
  · rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_runtime at rtRun
      reduce_at rtRun
      obtain ⟨⟨d, s2⟩, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st1 : Steps direct made avoid rows s s2 := by
        unfold FnLift.prim1 at pRun
        obtain ⟨⟨v, sa⟩, nv, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
        have sn := new_val_steps s _ good _ nv
        obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
        have siOk : F0Emit direct made si := by
          unfold ssa.lift.result_primitive at siRun
          obtain ⟨dsts1, _, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
          obtain rfl := Result.ok_injective siRun
          simp [F0Emit, LiftF0Compact.F0Prim]
        obtain ⟨sb, em, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective pRun)
        exact sn.trans (emit_f0 sa si siOk sn.1 sb em)
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨⟨rw', s3⟩, wRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st2 := st1.trans (write_steps s2 input _ _ idx st1.1 _ wRun)
      obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases rw' with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st2.lifted
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st2.lifted
    forward_state <;> exact step
  · rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, rtRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_runtime at rtRun
      reduce_at rtRun
      obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      obtain ⟨⟨r1, s2⟩, rd1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      have st1 := read_steps s input _ idx good _ rd1
      obtain ⟨cf1, hcf1, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        exact st1.lifted
      | Ok rv =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨arr, harr, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        dsimp only at rtRun
        obtain ⟨_, _, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨s3, pRun, rtRun⟩ := (bind_eq_ok _ _ _).mp rtRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective rtRun)
        unfold FnLift.prim0 at pRun
        obtain ⟨si, siRun, pRun⟩ := (bind_eq_ok _ _ _).mp pRun
        simp only [ssa.lift.effect_primitive] at siRun
        obtain rfl := Result.ok_injective siRun
        have hop : arr = .RecvMarkerUse ∨ arr = .RecvMarkerClear := by
          split at harr <;> first | exact .inl (Result.ok_injective harr).symm | exact .inr (Result.ok_injective harr).symm
        exact (st1.trans (emit_f0 s2 _ (by rcases hop with rfl | rfl <;> simp [F0Emit, LiftF0Compact.F0Prim]) st1.1 s3 pRun)).lifted
    forward_state <;> exact step

private theorem prim1_f0_steps {avoid rows : Nat} (s : FnLift) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (good : Good direct made avoid rows s)
    (hop : LiftF0Compact.F0Prim op) :
    Post (FnLift.prim1 s op args t none) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨_, after⟩ run
  unfold FnLift.prim1 at run
  obtain ⟨⟨_, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
  have st1 := new_val_steps s t good _ nv
  obtain ⟨si, resRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hsi : ∃ dsts, si = .Prim dsts op args none := by
    unfold ssa.lift.result_primitive at resRun
    obtain ⟨dsts1, _, resRun⟩ := (bind_eq_ok _ _ _).mp resRun
    exact ⟨dsts1, (Result.ok_injective resRun).symm⟩
  obtain ⟨dsts, rfl⟩ := hsi
  obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact st1.trans (emit_f0 s1 _ (by simpa [F0Emit] using hop) st1.1 s2 em)

private theorem read_f_steps_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput)
    (a : beam.BeamArg) (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.read_f s input a idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read_f at run
  cases a with
  | FReg r =>
    simp only at run
    obtain ⟨rid, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rid with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact Steps.refl good
    | some _ =>
      unfold FnLift.reg_val at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact Steps.refl good
  | FloatBits b =>
    simp only [bind_ok] at run
    obtain ⟨⟨_, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
    have st1 := new_val_steps s .F64 good _ nv
    obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact st1.trans (emit_f0 s1 _ (by simp [F0Emit]) st1.1 s2 em)
  | LiteralRef i =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases node with
    | FloatBits b =>
      simp only [bind_ok] at run
      obtain ⟨⟨_, s1⟩, nv, run⟩ := (bind_eq_ok _ _ _).mp run
      have st1 := new_val_steps s .F64 good _ nv
      obtain ⟨s2, em, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact st1.trans (emit_f0 s1 _ (by simp [F0Emit]) st1.1 s2 em)
    | _ =>
      simp only [bind_ok] at run
      obtain ⟨⟨r1, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      have st1 := read_steps s input (.LiteralRef i) idx good _ rd
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact st1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        simp only [lift, bind_ok] at run
        obtain ⟨⟨_, s2⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact st1.trans (prim1_f0_steps s1 .FloatUnbox _ .F64 st1.1 (by simp [LiftF0Compact.F0Prim]) _ pr)
  | _ =>
    simp only [bind_ok] at run
    obtain ⟨⟨r1, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
    have st1 := read_steps s input _ idx good _ rd
    obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact st1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s2⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact st1.trans (prim1_f0_steps s1 .FloatUnbox _ .F64 st1.1 (by simp [LiftF0Compact.F0Prim]) _ pr)

private theorem push_lit_hstack {s s1 : FnLift} {n : ssa.LitNode} {lit : Std.U32}
    (h : FnLift.push_lit s n = ok (lit, s1)) : s1.hstack = s.hstack := by
  unfold FnLift.push_lit at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

private theorem const_small_hstack {s s1 : FnLift} {v : Std.I64} {vi : ssa.ValId}
    (h : FnLift.const_small s v = ok (vi, s1)) : s1.hstack = s.hstack := by
  unfold FnLift.const_small at h
  obtain ⟨b, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact emit_constant_hstack s _ _ h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, sl⟩, pl, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [emit_constant_hstack sl _ _ h, push_lit_hstack pl]

private theorem read_hstack_any {s after : FnLift} {input : LiftInput} {a : beam.BeamArg} {idx : Usize}
    {res : core.result.Result ssa.ValId beamc_core.CompileError}
    (h : FnLift.read s input a idx = ok (res, after)) : after.hstack = s.hstack := by
  unfold FnLift.read at h
  cases a with
  | LiteralInt n =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨⟨_, s1⟩, smallRun, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact const_small_hstack smallRun
  | Atom _ => exact read_hstack s input _ idx (by trivial) _ h
  | XReg _ => exact read_hstack s input _ idx (by trivial) _ h
  | YReg _ => exact read_hstack s input _ idx (by trivial) _ h
  | LiteralRef _ => exact read_hstack s input _ idx (by trivial) _ h
  | Nil => exact read_hstack s input _ idx (by trivial) _ h
  | TypedReg _ _ _ =>
    obtain ⟨rid, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rid with
    | none =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    | some _ =>
      unfold FnLift.reg_val at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | FReg _ =>
    obtain ⟨rid, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rid with
    | none =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    | some _ =>
      unfold FnLift.reg_val at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | BigInt _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, sl⟩, pl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, ec, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [emit_constant_hstack sl _ _ ec, push_lit_hstack pl]
  | FloatBits _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨⟨_, sl⟩, pl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, ec, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [emit_constant_hstack sl _ _ ec, push_lit_hstack pl]
  | Unsigned _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, cs, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact const_small_hstack cs
  | Label _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | List _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | AllocList _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | Char _ =>
    simp only [FnLift.rid, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, cs, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact const_small_hstack cs

private theorem read_f_hstack {s after : FnLift} {input : LiftInput} {a : beam.BeamArg} {idx : Usize}
    {res : core.result.Result ssa.ValId beamc_core.CompileError}
    (h : FnLift.read_f s input a idx = ok (res, after)) : after.hstack = s.hstack := by
  unfold FnLift.read_f at h
  cases a with
  | FReg r =>
    simp only at h
    obtain ⟨rid, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rid with
    | none =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
    | some _ =>
      unfold FnLift.reg_val at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | FloatBits b =>
    simp only [bind_ok] at h
    obtain ⟨⟨_, s1⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨s2, em, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [congrArg FnLift.hstack (emit_shape s1 _ _ em), congrArg FnLift.hstack (new_val_shape s .F64 _ nv)]
  | LiteralRef i =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨node, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases node with
    | FloatBits b =>
      simp only [bind_ok] at h
      obtain ⟨⟨_, s1⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨s2, em, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [congrArg FnLift.hstack (emit_shape s1 _ _ em), congrArg FnLift.hstack (new_val_shape s .F64 _ nv)]
    | _ =>
      simp only [bind_ok] at h
      obtain ⟨⟨r1, s1⟩, rd, h⟩ := (bind_eq_ok _ _ _).mp h
      have hs1 := read_hstack_any rd
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, s2⟩, pr, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        unfold FnLift.prim1 at pr
        obtain ⟨⟨_, sm⟩, nv, pr⟩ := (bind_eq_ok _ _ _).mp pr
        obtain ⟨_, _, pr⟩ := (bind_eq_ok _ _ _).mp pr
        obtain ⟨se, em, pr⟩ := (bind_eq_ok _ _ _).mp pr
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective pr)
        rw [congrArg FnLift.hstack (emit_shape sm _ _ em), congrArg FnLift.hstack (new_val_shape s1 .F64 _ nv), hs1]
  | _ =>
    simp only [bind_ok] at h
    obtain ⟨⟨r1, s1⟩, rd, h⟩ := (bind_eq_ok _ _ _).mp h
    have hs1 := read_hstack_any rd
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hs1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      obtain rfl := Result.ok_injective hcf
      simp only [lift, bind_ok] at h
      obtain ⟨⟨_, s2⟩, pr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      unfold FnLift.prim1 at pr
      obtain ⟨⟨_, sm⟩, nv, pr⟩ := (bind_eq_ok _ _ _).mp pr
      obtain ⟨_, _, pr⟩ := (bind_eq_ok _ _ _).mp pr
      obtain ⟨se, em, pr⟩ := (bind_eq_ok _ _ _).mp pr
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective pr)
      rw [congrArg FnLift.hstack (emit_shape sm _ _ em), congrArg FnLift.hstack (new_val_shape s1 .F64 _ nv), hs1]

theorem emit_float {operands : beam.BeamInstr → Prop} {code : Nat}
    (which : code = 96 ∨ code = 97 ∨ code = 98 ∨ code = 99 ∨ code = 100 ∨ code = 101 ∨ code = 102) :
    EmitOk ⟨code, operands⟩ := by
  emit_start
  have h : ins.opcode = 96#u16 ∨ ins.opcode = 97#u16 ∨ ins.opcode = 98#u16 ∨ ins.opcode = 99#u16 ∨
      ins.opcode = 100#u16 ∨ ins.opcode = 101#u16 ∨ ins.opcode = 102#u16 := by
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (UScalar.eq_of_val_eq op)
    · exact .inr (.inl (UScalar.eq_of_val_eq op))
    · exact .inr (.inr (.inl (UScalar.eq_of_val_eq op)))
    · exact .inr (.inr (.inr (.inl (UScalar.eq_of_val_eq op))))
    · exact .inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq op)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq op))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (UScalar.eq_of_val_eq op))))))
  rcases h with h | h | h | h | h | h | h
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; dsimp only at flRun
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨src_f, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨dst_f, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases src_f <;> cases dst_f <;> simp only [↓reduceIte, Bool.false_eq_true] at flRun
      · obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st1 := read_steps s input ba idx good _ rd
        obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact st1.lifted
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨⟨rw0, s3⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st2 := write_steps s2 input ba1 v idx st1.1 _ wr
          obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (st1.trans st2).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (st1.trans st2).lifted
      · obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st1 := read_f_steps_f0 s input ba idx good _ rd
        obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact st1.lifted
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨⟨rw0, s3⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st2 := write_steps s2 input ba1 v idx st1.1 _ wr
          obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (st1.trans st2).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (st1.trans st2).lifted
      · obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st1 := read_f_steps_f0 s input ba idx good _ rd
        obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact st1.lifted
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨d, s3⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st2 := prim1_f0_steps s2 .FloatBox _ .Term st1.1 (by simp [LiftF0Compact.F0Prim]) _ pr
          obtain ⟨⟨rw0, s4⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st3 := write_steps s3 input ba1 d idx st2.1 _ wr
          obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact ((st1.trans st2).trans st3).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact ((st1.trans st2).trans st3).lifted
      · obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st1 := read_f_steps_f0 s input ba idx good _ rd
        obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact st1.lifted
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨⟨rw0, s3⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st2 := write_steps s2 input ba1 v idx st1.1 _ wr
          obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (st1.trans st2).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (st1.trans st2).lifted
    forward_state <;> exact step
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; dsimp only at flRun
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      have st1 := read_steps s input ba idx good _ rd
      obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
        exact st1.lifted
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        have hhs : s2.hstack.val = [] := by rw [read_hstack_any rd, noHandler]
        rw [exc_edge_empty s2 input idx hhs] at flRun
        simp only [bind_ok] at flRun
        obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨d, s3⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st2 := prim1_f0_steps s2 .FloatFromTerm _ .F64 st1.1 (by simp [LiftF0Compact.F0Prim]) _ pr
        obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨rw0, s4⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st3 := write_steps s3 input ba1 d idx st2.1 _ wr
        obtain ⟨cf2, hcf2, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases rw0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact ((st1.trans st2).trans st3).lifted
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact ((st1.trans st2).trans st3).lifted
    forward_state <;> exact step
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; dsimp only at flRun
      obtain ⟨fop, hfop, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain rfl : fop = .Add := (Result.ok_injective hfop).symm
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      have st1 := read_f_steps_f0 s input ba idx good _ rd
      obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
        exact st1.lifted
      | Ok v0 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨r1, s3⟩, rd1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st2 := read_f_steps_f0 s2 input ba1 idx st1.1 _ rd1
        obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact (st1.trans st2).lifted
        | Ok v1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          have hhs : s3.hstack.val = [] := by rw [read_f_hstack rd1, read_f_hstack rd, noHandler]
          rw [exc_edge_empty s3 input idx hhs] at flRun
          simp only [bind_ok] at flRun
          obtain ⟨cf2, hcf2, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨d, s4⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st3 := prim1_f0_steps s3 (.FloatArith .Add) _ .F64 st2.1 (by simp [LiftF0Compact.F0Prim]) _ pr
          obtain ⟨ba2, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨rw0, s5⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st4 := write_steps s4 input ba2 d idx st3.1 _ wr
          obtain ⟨cf3, hcf3, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
    forward_state <;> exact step
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; dsimp only at flRun
      obtain ⟨fop, hfop, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain rfl : fop = .Sub := (Result.ok_injective hfop).symm
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      have st1 := read_f_steps_f0 s input ba idx good _ rd
      obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
        exact st1.lifted
      | Ok v0 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨r1, s3⟩, rd1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st2 := read_f_steps_f0 s2 input ba1 idx st1.1 _ rd1
        obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact (st1.trans st2).lifted
        | Ok v1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          have hhs : s3.hstack.val = [] := by rw [read_f_hstack rd1, read_f_hstack rd, noHandler]
          rw [exc_edge_empty s3 input idx hhs] at flRun
          simp only [bind_ok] at flRun
          obtain ⟨cf2, hcf2, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨d, s4⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st3 := prim1_f0_steps s3 (.FloatArith .Sub) _ .F64 st2.1 (by simp [LiftF0Compact.F0Prim]) _ pr
          obtain ⟨ba2, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨rw0, s5⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st4 := write_steps s4 input ba2 d idx st3.1 _ wr
          obtain ⟨cf3, hcf3, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
    forward_state <;> exact step
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; dsimp only at flRun
      obtain ⟨fop, hfop, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain rfl : fop = .Mul := (Result.ok_injective hfop).symm
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      have st1 := read_f_steps_f0 s input ba idx good _ rd
      obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
        exact st1.lifted
      | Ok v0 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨r1, s3⟩, rd1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st2 := read_f_steps_f0 s2 input ba1 idx st1.1 _ rd1
        obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact (st1.trans st2).lifted
        | Ok v1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          have hhs : s3.hstack.val = [] := by rw [read_f_hstack rd1, read_f_hstack rd, noHandler]
          rw [exc_edge_empty s3 input idx hhs] at flRun
          simp only [bind_ok] at flRun
          obtain ⟨cf2, hcf2, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨d, s4⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st3 := prim1_f0_steps s3 (.FloatArith .Mul) _ .F64 st2.1 (by simp [LiftF0Compact.F0Prim]) _ pr
          obtain ⟨ba2, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨rw0, s5⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st4 := write_steps s4 input ba2 d idx st3.1 _ wr
          obtain ⟨cf3, hcf3, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
    forward_state <;> exact step
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; dsimp only at flRun
      obtain ⟨fop, hfop, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain rfl : fop = .Div := (Result.ok_injective hfop).symm
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      have st1 := read_f_steps_f0 s input ba idx good _ rd
      obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
        exact st1.lifted
      | Ok v0 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨r1, s3⟩, rd1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st2 := read_f_steps_f0 s2 input ba1 idx st1.1 _ rd1
        obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact (st1.trans st2).lifted
        | Ok v1 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          have hhs : s3.hstack.val = [] := by rw [read_f_hstack rd1, read_f_hstack rd, noHandler]
          rw [exc_edge_empty s3 input idx hhs] at flRun
          simp only [bind_ok] at flRun
          obtain ⟨cf2, hcf2, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨d, s4⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st3 := prim1_f0_steps s3 (.FloatArith .Div) _ .F64 st2.1 (by simp [LiftF0Compact.F0Prim]) _ pr
          obtain ⟨ba2, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨⟨rw0, s5⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          have st4 := write_steps s4 input ba2 d idx st3.1 _ wr
          obtain ⟨cf3, hcf3, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          cases rw0 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
            obtain rfl := Result.ok_injective hcf3
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
            exact (((st1.trans st2).trans st3).trans st4).lifted
    forward_state <;> exact step
  · rw [h] at run; reduce_at run
    obtain ⟨⟨r, s1⟩, flRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step : Lifted direct made avoid rows s s1 := by
      unfold FnLift.lift_float at flRun; simp only [bind_ok] at flRun
      obtain ⟨ba, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      obtain ⟨⟨r0, s2⟩, rd, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      have st1 := read_f_steps_f0 s input ba idx good _ rd
      obtain ⟨cf, hcf, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
        exact st1.lifted
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        have hhs : s2.hstack.val = [] := by rw [read_f_hstack rd, noHandler]
        rw [exc_edge_empty s2 input idx hhs] at flRun
        simp only [bind_ok] at flRun
        obtain ⟨cf1, hcf1, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
        obtain rfl := Result.ok_injective hcf1
        obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨d, s3⟩, pr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st2 := prim1_f0_steps s2 (.FloatArith .Neg) _ .F64 st1.1 (by simp [LiftF0Compact.F0Prim]) _ pr
        obtain ⟨ba1, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        obtain ⟨⟨rw0, s4⟩, wr, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        have st3 := write_steps s3 input ba1 d idx st2.1 _ wr
        obtain ⟨cf2, hcf2, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
        cases rw0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, _, flRun⟩ := (bind_eq_ok _ _ _).mp flRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact ((st1.trans st2).trans st3).lifted
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
          obtain rfl := Result.ok_injective hcf2
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective flRun)
          exact ((st1.trans st2).trans st3).lifted
    forward_state <;> exact step

/-- **The `emits` field of every opcode of `wideOps`.** -/
theorem emits_wide : ∀ op ∈ wideOps, EmitOk ⟨op.val, wideShape op.val⟩ := by
  intro op mem
  simp only [wideOps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 15 exact emit_typeTest (by simp [typeTestOps])
  · rw [show (58#u16 : U16).val = 58 by simp]; exact emit_testArity
  · rw [show (159#u16 : U16).val = 159 by simp]; exact emit_isTaggedTuple
  · exact emit_data (.inl rfl)
  · exact emit_data (.inr (.inl rfl))
  · exact emit_data (.inr (.inr (.inl rfl)))
  · rw [show (162#u16 : U16).val = 162 by simp]; exact emit_getHd
  · exact emit_data (.inr (.inr (.inr (.inl rfl))))
  · exact emit_data (.inr (.inr (.inr (.inr rfl))))
  iterate 6 exact emit_compare (by simp [compareOps])
  · rw [show (136#u16 : U16).val = 136 by simp]; exact emit_trim
  · exact emit_tagged (.inl rfl)
  · rw [show (73#u16 : U16).val = 73 by simp]; exact emit_ifEnd
  · exact emit_tagged (.inr (.inl rfl))
  · exact emit_tagged (.inr (.inr (.inr rfl)))
  · rw [show (9#u16 : U16).val = 9 by simp]; exact emit_bif0
  iterate 6 exact emit_bif_wide (by simp [namedBifOps])
  · rw [show (7#u16 : U16).val = 7 by simp]; exact emit_callExt
  · rw [show (8#u16 : U16).val = 8 by simp]; exact emit_callExtLast
  · rw [show (169#u16 : U16).val = 169 by simp]; exact emit_swap
  · rw [show (64#u16 : U16).val = 64 by simp]; exact emit_move
  · rw [show (171#u16 : U16).val = 171 by simp]
    refine emit_makeFun fun ins shape => ?_
    obtain ⟨_, _, _, args, _⟩ : makeFunWideShape ins := by simpa [wideShape, bifOpcodes] using shape
    exact ⟨_, _, _, args⟩
  · rw [show (59#u16 : U16).val = 59 by simp]
    refine emit_selectVal.mono fun ins shape => selectShape.any (subject := Frontend.IsReg) ?_
    simpa [wideShape, bifOpcodes, selectWideShape] using shape
  · rw [show (60#u16 : U16).val = 60 by simp]
    refine emit_selectArity.mono fun ins shape => selectShape.any (subject := Frontend.IsReg) ?_
    simpa [wideShape, bifOpcodes, selectWideShape] using shape
  · exact emit_typeTest (by simp [typeTestOps])
  · rw [show (112#u16 : U16).val = 112 by simp]; exact emit_apply
  · rw [show (113#u16 : U16).val = 113 by simp]; exact emit_applyLast
  · exact emit_putMap_wide (.inl rfl)
  · exact emit_putMap_wide (.inr rfl)
  · rw [show (157#u16 : U16).val = 157 by simp]; exact emit_mapFields
  · rw [show (158#u16 : U16).val = 158 by simp]; exact emit_getMap
  · rw [show (177#u16 : U16).val = 177 by simp]; exact emit_bsCreateBin
  · rw [show (181#u16 : U16).val = 181 by simp]; exact emit_updateRecord
  · rw [show (20#u16 : U16).val = 20 by simp]; exact emit_send
  · exact emit_recv_empty (.inl rfl)
  · exact emit_recv_empty (.inr rfl)
  · rw [show (23#u16 : U16).val = 23 by simp]; exact emit_loopRec
  · rw [show (24#u16 : U16).val = 24 by simp]; exact emit_loopRecEnd
  · rw [show (25#u16 : U16).val = 25 by simp]; exact emit_wait
  · rw [show (26#u16 : U16).val = 26 by simp]; exact emit_waitTimeout
  · exact emit_recvMarker (.inl rfl)
  · exact emit_recvMarker (.inr (.inl rfl))
  · exact emit_recvMarker (.inr (.inr (.inl rfl)))
  · exact emit_recvMarker (.inr (.inr (.inr rfl)))
  · exact emit_float (.inl rfl)
  · exact emit_float (.inr (.inl rfl))
  · exact emit_float (.inr (.inr (.inl rfl)))
  · exact emit_float (.inr (.inr (.inr (.inl rfl))))
  · exact emit_float (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact emit_float (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  · exact emit_float (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  · exact emit_try (.inl rfl)
  · exact emit_try (.inr rfl)
  · rw [show (106#u16 : U16).val = 106 by simp]; exact emit_tryCase
  · exact emit_tagged (.inr (.inr (.inl rfl)))
  · rw [show (108#u16 : U16).val = 108 by simp]; exact emit_raise
  · rw [show (115#u16 : U16).val = 115 by simp]; exact emit_isFunction2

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
