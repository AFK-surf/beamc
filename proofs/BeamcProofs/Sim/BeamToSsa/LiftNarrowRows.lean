import BeamcProofs.Sim.BeamToSsa.LiftNarrowRowsData
import BeamcProofs.Sim.BeamToSsa.LiftNarrowEmit
import BeamcProofs.Sim.BeamToSsa.LiftNarrowMakeFun
import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule

/-!
# Handler-tolerant `DirectRow` / `DirectTerm` preservation for `lift_instr`, `lift_block`, `lift_all`, `lift_function`

Assembles:
* `LiftNarrowEmit` for `lift_named_call` opcodes `{4, 5, 6, 7, 8, 78}` (`call`, `call_last`,
  `call_only`, `call_ext`, `call_ext_last`, `call_ext_only`),
* `LiftNarrowMakeFun` for `lift_apply_or_make_fun` opcode `{171}` (`make_fun3`),
* `LiftNarrowRowsData` (`direct_effects` + `Worker.*`) for every other opcode,
* `LiftNarrowCall.compacted_direct` for `compact_and_mark_loops_core`.

Zero `hstack = []`, zero `admitted_not_push`, zero `admitted_not_handler`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowRows

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Lean.Order Aeneas.Data.Coinductive
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val push_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa.LiftNarrowCall (DirectRow DirectTerm DirectRowsOk DGood)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Grows lift_instr_grows block_finish_grows)
open scoped BeamcProofs.Sim.BeamToSsa.LiftNarrowRows.Worker

variable {direct made : ssa.FuncId → Nat → Prop}

/-- Call and closure obligations on a lifted module, with no handler-free premise. -/
structure CallsNarrow (direct made : ssa.FuncId → Nat → Prop) (input : LiftInput) : Prop where
  ext : ∀ ins ∈ input.m.code.val,
    (ins.opcode = 7#u16 ∨ ins.opcode = 8#u16 ∨ ins.opcode = 78#u16) →
    ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (idx : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      ins.args.val[0]? = some a0 → ssa.lift.uval a0 = ok n →
      ins.args.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) idx = ok (.Ok args) →
      direct c args.val.length
  local_ : ∀ ins ∈ input.m.code.val,
    (ins.opcode = 4#u16 ∨ ins.opcode = 5#u16 ∨ ins.opcode = 6#u16) →
    ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (idx : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      ins.args.val[0]? = some a0 → ssa.lift.uval a0 = ok n →
      ins.args.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l idx = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) idx = ok (.Ok args) →
      direct c args.val.length
  made_ : ∀ ins ∈ input.m.code.val, ins.opcode = 171#u16 →
    (∀ x, ins.args.val[2]? = some x → ∃ l, x = .List l) ∧
    ∀ (a0 : beam.BeamArg) (i : U64) (fe : beam.FunEntry) (c : ssa.FuncId) (st : FnLift) (idx : Usize)
      (l : alloc.vec.Vec beam.BeamArg),
      ins.args.val[0]? = some a0 → ssa.lift.uval a0 = ok i →
      input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe →
      FnLift.local_callee st input fe.label idx = ok (.Ok c) →
      ins.args.val[2]? = some (.List l) →
      made c l.val.length

private theorem from_residual_err {α : Type} (e : CompileError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame CompileError) (core.result.Result.Err e) =
    ok (core.result.Result.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  simp [core.convert.FromSame.from, Bind.bind]

/-- Helper to unwrap the `.Ok` branch of a `lift_instr` call to a sub-helper returning `Result Unit`. -/
private theorem lift_instr_wrap_ok {r : core.result.Result Unit CompileError} {s1 after : FnLift}
    {step : Usize}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok 0#usize, s1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (r1, s1)) = ok (core.result.Result.Ok step, after)) :
    (∃ u, r = .Ok u) ∧ s1 = after := by
  obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨⟨u, rfl⟩, eq⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨r1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [from_residual_err] at h1
    obtain rfl := Result.ok_injective h1
    obtain ⟨eq, _⟩ := Prod.mk.inj (Result.ok_injective h)
    cases eq

/-- `lift_named_call` for opcodes outside `{4, 5, 6, 7, 8, 78}` emits no `CallDirect` or `TailCallDirect`. -/
theorem lift_named_call_other (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize)
    (notDirect : op ≠ 4#u16 ∧ op ≠ 5#u16 ∧ op ≠ 6#u16 ∧ op ≠ 7#u16 ∧ op ≠ 8#u16 ∧ op ≠ 78#u16) :
    Holds direct made (FnLift.lift_named_call self input a op idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_named_call
  direct_effects

/-- `lift_apply_or_make_fun` for opcodes outside `{171}` (`112`, `113`) emits no `MakeFun`. -/
theorem lift_apply_or_make_fun_other (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) (notMake : op ≠ 171#u16) :
    Holds direct made (FnLift.lift_apply_or_make_fun self input a op idx)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_apply_or_make_fun
  direct_effects

/-- `Worker` form of `lift_named_call_other` for `direct_effects`. -/
theorem Worker.lift_named_call (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize)
    (notDirect : op ≠ 4#u16 ∧ op ≠ 5#u16 ∧ op ≠ 6#u16 ∧ op ≠ 7#u16 ∧ op ≠ 8#u16 ∧ op ≠ 78#u16) :
    Holds direct made (FnLift.lift_named_call self input a op idx)
      (fun out => DGood direct made out.2) (DGood direct made self) :=
  lift_named_call_other self input a op idx notDirect

/-- `Worker` form of `lift_apply_or_make_fun_other` for `direct_effects`. -/
theorem Worker.lift_apply_or_make_fun (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) (notMake : op ≠ 171#u16) :
    Holds direct made (FnLift.lift_apply_or_make_fun self input a op idx)
      (fun out => DGood direct made out.2) (DGood direct made self) :=
  lift_apply_or_make_fun_other self input a op idx notMake

macro_rules
  | `(tactic| direct_side) => `(tactic| first
    | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (first | assumption | decide | omega))
    | (first | assumption | decide | omega))
/-- Executing one instruction preserves `DGood` whenever it returns `.Ok`. -/
theorem lift_instr_direct {self after : FnLift} {input : LiftInput} {idx b : Usize}
    {step : Usize} (good : DGood direct made self) (fits : self.blocks.val.length < 2 ^ 32)
    (calls : CallsNarrow direct made input)
    (run : FnLift.lift_instr self input idx b = ok (.Ok step, after)) :
    DGood direct made after := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins, insAt, run⟩ := (bind_eq_ok _ _ _).mp run
  have insMem : ins ∈ input.m.code.val := by
    obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ insAt
    exact List.getElem_mem inside
  by_cases h4 : ins.opcode = 4#u16
  · rw [h4] at run
    obtain ⟨⟨r, s1⟩, ncRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    exact LiftNarrowCall.lift_local_call_direct self input (alloc.vec.Vec.deref ins.args) idx good fits
      (by simpa only [deref_val] using calls.local_ ins insMem (.inl h4)) u s1 ncRun
  by_cases h5 : ins.opcode = 5#u16
  · rw [h5] at run
    obtain ⟨⟨r, s1⟩, ncRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    exact LiftNarrowCall.lift_local_tail_direct self input (alloc.vec.Vec.deref ins.args) (.inl rfl) idx good
      (by simpa only [deref_val] using calls.local_ ins insMem (.inr (.inl h5))) u s1 ncRun
  by_cases h6 : ins.opcode = 6#u16
  · rw [h6] at run
    obtain ⟨⟨r, s1⟩, ncRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    exact LiftNarrowCall.lift_local_tail_direct self input (alloc.vec.Vec.deref ins.args) (.inr rfl) idx good
      (by simpa only [deref_val] using calls.local_ ins insMem (.inr (.inr h6))) u s1 ncRun
  by_cases h7 : ins.opcode = 7#u16
  · rw [h7] at run
    obtain ⟨⟨r, s1⟩, ncRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    exact LiftNarrowCall.lift_ext_call_direct self input (alloc.vec.Vec.deref ins.args) idx good fits
      (by simpa only [deref_val] using calls.ext ins insMem (.inl h7)) u s1 ncRun
  by_cases h8 : ins.opcode = 8#u16
  · rw [h8] at run
    obtain ⟨⟨r, s1⟩, ncRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    exact LiftNarrowCall.lift_ext_tail_direct self input (alloc.vec.Vec.deref ins.args) (.inl rfl) idx good
      (by simpa only [deref_val] using calls.ext ins insMem (.inr (.inl h8))) u s1 ncRun
  by_cases h78 : ins.opcode = 78#u16
  · rw [h78] at run
    obtain ⟨⟨r, s1⟩, ncRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    exact LiftNarrowCall.lift_ext_tail_direct self input (alloc.vec.Vec.deref ins.args) (.inr rfl) idx good
      (by simpa only [deref_val] using calls.ext ins insMem (.inr (.inr h78))) u s1 ncRun
  by_cases h171 : ins.opcode = 171#u16
  · rw [h171] at run
    obtain ⟨⟨r, s1⟩, mfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨u, rfl⟩, rfl⟩ := lift_instr_wrap_ok run
    obtain ⟨isList, mades⟩ := calls.made_ ins insMem h171
    exact LiftNarrowCall.lift_make_fun_direct self input (alloc.vec.Vec.deref ins.args) idx good
      (by simpa only [deref_val] using isList)
      (by intro a0 i fe c st l; simpa only [deref_val] using mades a0 i fe c st idx l) (.Ok u, s1) mfRun
  · -- Remaining opcodes go through `LiftNarrowRowsData` / `Worker.lift_named_call` /
    -- `Worker.lift_apply_or_make_fun`.
    revert run
    intro run
    refine (show Holds direct made _ (fun out => DGood direct made out.2) (DGood direct made self) from ?_)
      good (core.result.Result.Ok step, after) run
    direct_effects

section LoopGrow

unseal Result

private theorem rowsGrow_length {a b : List ssa.SsaBlock}
    (h : BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.RowsGrow a b) : a.length ≤ b.length := by
  by_contra gt
  have lt : b.length < a.length := Nat.lt_of_not_ge gt
  obtain ⟨next, atNext, _⟩ := h.1 b.length a[b.length] (List.getElem?_eq_getElem lt)
  have := (List.getElem?_eq_some_iff.mp atNext).1
  omega

/-- Induct over successful loop executions with forward `Grows` and a post-state `< 2 ^ 32` block bound. -/
theorem loop_grow_direct {α β : Type} (body : α → Result (ControlFlow α β))
    (g : α → FnLift) (outG : β → FnLift) (P : β → Prop)
    (hstepG : ∀ x x', body x = ok (cont x') → Grows (g x) (g x'))
    (hdoneG : ∀ x y, body x = ok (done y) → Grows (g x) (outG y))
    (hstep : ∀ x x', DGood direct made (g x) → (g x).blocks.val.length < 2 ^ 32 →
      body x = ok (cont x') → DGood direct made (g x'))
    (hdone : ∀ x y, DGood direct made (g x) → (g x).blocks.val.length < 2 ^ 32 →
      P y → body x = ok (done y) → DGood direct made (outG y)) :
    ∀ x y, loop body x = ok y →
      Grows (g x) (outG y) ∧
      (DGood direct made (g x) → (outG y).blocks.val.length < 2 ^ 32 → P y → DGood direct made (outG y)) := by
  refine loop.fixpoint_induct body
    (fun run => ∀ x y, run x = ok y →
      Grows (g x) (outG y) ∧
      (DGood direct made (g x) → (outG y).blocks.val.length < 2 ^ 32 → P y → DGood direct made (outG y))) ?_ ?_
  · refine admissible_pi_apply (fun x (r : Result β) => ∀ y, r = ok y →
      Grows (g x) (outG y) ∧
      (DGood direct made (g x) → (outG y).blocks.val.length < 2 ^ 32 → P y → DGood direct made (outG y))) ?_
    intro x c hc hgood y hret
    have hmem := ITree.csup_ret_mem (E := RustEffect) (R := β) (c := c) (value := y) hc hret
    exact hgood _ hmem y rfl
  · intro run ih x y hr
    rw [BeamcProofs.Ssa.bind_eq_ok] at hr
    obtain ⟨step, hstepRun, hr⟩ := hr
    cases step with
    | cont x' =>
      obtain ⟨gRest, okRest⟩ := ih x' y hr
      have gStep := hstepG x x' hstepRun
      refine ⟨gStep.trans gRest, fun okX fits hp => ?_⟩
      have xFits : (g x).blocks.val.length < 2 ^ 32 := by
        have := rowsGrow_length gStep.rows; have := rowsGrow_length gRest.rows; omega
      exact okRest (hstep x x' okX xFits hstepRun) fits hp
    | done z =>
      simp at hr; subst y
      have gEnd := hdoneG x z hstepRun
      refine ⟨gEnd, fun okX fits hp => ?_⟩
      have xFits : (g x).blocks.val.length < 2 ^ 32 := by
        have := rowsGrow_length gEnd.rows; omega
      exact hdone x z okX xFits hp hstepRun

end LoopGrow

/-- Helper: the fallthrough tail of `lift_block_loop2.body` always returns `done`. -/
private theorem block_loop2_tail_not_cont {input : LiftInput} {b : Usize} {s : FnLift}
    {i1 : Usize} {out : ControlFlow (FnLift × Usize) ((core.result.Result Unit CompileError) × FnLift)}
    (h : (do
      let b2 := core.option.Option.is_some s.cur
      if b2 then do
        let i2 ← b + 1#usize
        let i3 := alloc.vec.Vec.len s.bstart
        if i2 >= i3 then do
          let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
          ok (done (core.result.Result.Err ce, s))
        else do
          let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
          if i4 = ssa.program.NONE then do
            let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
            ok (done (core.result.Result.Err ce, s))
          else do
            let r ← FnLift.edge_args s input i2 none i1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val => do
              let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
              let self1 ← FnLift.terminate s (ssa.SsaTerm.Jump i5 val)
              ok (done (core.result.Result.Ok (), self1))
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame CompileError) residual
              ok (done (r1, s))
      else ok (done (core.result.Result.Ok (), s))) = ok out) :
    ∀ x, out ≠ cont x := by
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      intro x eq; rw [eq] at h; cases Result.ok_injective h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        intro x eq; rw [eq] at h; cases Result.ok_injective h
      · obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r with
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          intro x eq; rw [eq] at h; cases Result.ok_injective h
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          intro x eq; rw [eq] at h; cases Result.ok_injective h
  · intro x eq; rw [eq] at h; cases Result.ok_injective h

/-- Helper: a `done (.Ok (), _)` from the fallthrough tail of `lift_block_loop2.body` preserves `DGood`. -/
private theorem block_loop2_tail_done_ok {input : LiftInput} {b : Usize} {s after : FnLift}
    {i1 : Usize} (okS : DGood direct made s)
    (h : (do
      let b2 := core.option.Option.is_some s.cur
      if b2 then do
        let i2 ← b + 1#usize
        let i3 := alloc.vec.Vec.len s.bstart
        if i2 >= i3 then do
          let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
          ok (done (core.result.Result.Err ce, s))
        else do
          let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
          if i4 = ssa.program.NONE then do
            let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
            ok (done (core.result.Result.Err ce, s))
          else do
            let r ← FnLift.edge_args s input i2 none i1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val => do
              let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
              let self1 ← FnLift.terminate s (ssa.SsaTerm.Jump i5 val)
              ok (done (core.result.Result.Ok (), self1))
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame CompileError) residual
              ok (done (r1, s))
      else ok (done (core.result.Result.Ok (), s))) =
      ok (ControlFlow.done (α := FnLift × Usize) (core.result.Result.Ok (), after))) :
    DGood direct made after := by
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
      · obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r with
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨t, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨s1, termRun, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))
          exact (LiftNarrowCall.terminate_direct s (ssa.SsaTerm.Jump t val) (by trivial) okS s1 termRun).1
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨r1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
          rw [from_residual_err] at h1
          obtain rfl := Result.ok_injective h1
          cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))
    exact okS

/-- Unwrap a `cont` step of `lift_block_loop2.body`. -/
private theorem block_loop2_cont {input : LiftInput} {b : Usize} {s s1 : FnLift} {j j1 : Usize}
    (stepRun : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits b s j =
      ok (cont (s1, j1))) :
    ∃ skip, FnLift.lift_instr s input j b = ok (core.result.Result.Ok skip, s1) := by
  unfold FnLift.lift_block_loop2.body at stepRun
  obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
  split at stepRun
  · dsimp only at stepRun
    split at stepRun
    · obtain ⟨⟨r, s'⟩, instrRun, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
      obtain ⟨cf, cfRun, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
        cases Result.ok_injective stepRun
      | Ok skip =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
        obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stepRun))
        exact ⟨skip, instrRun⟩
    · cases Result.ok_injective stepRun
  · exact absurd rfl (block_loop2_tail_not_cont stepRun (s1, j1))

/-- A `done (.Ok (), _)` step of `lift_block_loop2.body` preserves `DGood`. -/
private theorem block_loop2_done_ok {input : LiftInput} {b : Usize} {s after : FnLift} {j : Usize}
    (okS : DGood direct made s)
    (doneRun : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits b s j =
      ok (done (core.result.Result.Ok (), after))) :
    DGood direct made after := by
  unfold FnLift.lift_block_loop2.body at doneRun
  obtain ⟨_, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
  split at doneRun
  · dsimp only at doneRun
    split at doneRun
    · obtain ⟨⟨r, _⟩, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
      obtain ⟨cf, cfRun, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
        obtain ⟨_, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
        cases Result.ok_injective doneRun
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨r1, h1, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
        rw [from_residual_err] at h1
        obtain rfl := Result.ok_injective h1
        cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective doneRun))).1
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective doneRun))
      exact okS
  · exact block_loop2_tail_done_ok okS doneRun

/-- `lift_block_loop2` preserves `DGood` and grows `blocks` whenever it finishes with `.Ok ()`
and fewer than `2 ^ 32` blocks. -/
theorem lift_block_loop2_direct {input : LiftInput} {b : Usize}
    (calls : CallsNarrow direct made input) {self after : FnLift} {i : Usize}
    (run : FnLift.lift_block_loop2 self input.atoms input.extra input.m input.mc input.lits b i =
      ok (core.result.Result.Ok (), after)) :
    self.blocks.val.length ≤ after.blocks.val.length ∧
      (DGood direct made self → after.blocks.val.length < 2 ^ 32 → DGood direct made after) := by
  have hall := loop_grow_direct
    (body := fun (c : FnLift × Usize) =>
      FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits b c.1 c.2)
    (g := Prod.fst) (outG := Prod.snd) (P := fun out => ∃ u, out.1 = core.result.Result.Ok u)
    (hstepG := by
      rintro ⟨s, j⟩ ⟨s1, j1⟩ stepRun
      obtain ⟨_, instrRun⟩ := block_loop2_cont stepRun
      exact lift_instr_grows instrRun)
    (hdoneG := fun ⟨s, j⟩ out doneRun => block_finish_grows doneRun)
    (hstep := by
      rintro ⟨s, j⟩ ⟨s1, j1⟩ okS fits stepRun
      obtain ⟨_, instrRun⟩ := block_loop2_cont stepRun
      exact lift_instr_direct okS fits calls instrRun)
    (hdone := by
      rintro ⟨s, j⟩ ⟨res, fin⟩ okS _ hp doneRun
      cases res with
      | Err _ => obtain ⟨_, h⟩ := hp; cases h
      | Ok _ => exact block_loop2_done_ok okS doneRun)
    (self, i) (core.result.Result.Ok (), after)
  obtain ⟨grows, ok⟩ := hall (by simpa [FnLift.lift_block_loop2] using run)
  exact ⟨rowsGrow_length grows.rows, fun good fits => ok good fits ⟨(), rfl⟩⟩

/-- `lift_block` preserves `DGood` and never shrinks `blocks`. -/
theorem lift_block_direct {self after : FnLift} {input : LiftInput} {b : Usize}
    (calls : CallsNarrow direct made input)
    (run : FnLift.lift_block self input b = ok (core.result.Result.Ok (), after)) :
    self.blocks.val.length ≤ after.blocks.val.length ∧
      (DGood direct made self → after.blocks.val.length < 2 ^ 32 → DGood direct made after) := by
  unfold FnLift.lift_block at run
  obtain ⟨⟨v, i0, fi, l, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hclear : v7 = self.blocks := by
    unfold FnLift.lift_block_loop0 at clearRun
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × Usize) => FnLift.lift_block_loop0.body c.1 c.2)
      (invariant := fun (c : FnLift × Usize) => c.1.blocks = self.blocks)
      (property := fun out => out.2.2.2.2.2.2.2.2.2.2.1 = self.blocks)
      rfl ?_ _ clearRun
    rintro ⟨c, r⟩ hc out step
    dsimp only at hc step
    unfold FnLift.lift_block_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      exact hc
    · obtain rfl := Result.ok_injective step
      exact hc
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨lenLe, ok⟩ := lift_block_loop2_direct calls run
  refine ⟨by rw [← hclear]; exact lenLe,
    fun good fits => ok (by dsimp only [DGood]; rw [hclear]; exact good) fits⟩

/-- `FunctionEmissionSteps` preserves `DGood` and never shrinks `blocks`. -/
theorem function_emission_direct {input : LiftInput} {start fin : FnLift × Usize}
    (calls : CallsNarrow direct made input)
    (walk : LiftCfgSim.FunctionEmissionSteps input start fin) :
    start.1.blocks.val.length ≤ fin.1.blocks.val.length ∧
      (DGood direct made start.1 → fin.1.blocks.val.length < 2 ^ 32 → DGood direct made fin.1) := by
  induction walk with
  | refl => exact ⟨le_refl _, fun ok _ => ok⟩
  | skip _ _ _ ih => exact ih
  | @emit state emitted _ _ _ _ blockRun _ ih =>
    obtain ⟨lenRest, okRest⟩ := ih
    obtain ⟨lenBlock, okBlock⟩ := lift_block_direct calls blockRun
    refine ⟨le_trans lenRest lenBlock, fun good fits => ?_⟩
    have midFits : state.blocks.val.length < 2 ^ 32 := lt_of_le_of_lt lenBlock fits
    exact okBlock (okRest good midFits) fits

/-- Handler-tolerant `lift_all`: every block emitted satisfies `DirectRow` and `DirectTerm`. -/
theorem lift_all_direct {ready emitted : FnLift} {input : LiftInput}
    (blocksEmpty : ready.blocks.val = [])
    (calls : CallsNarrow direct made input)
    (fits : emitted.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_all ready input = ok (core.result.Result.Ok (), emitted)) :
    DirectRowsOk direct made emitted.blocks.val := by
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total,
    allocated, arguments, installed, planned, jump, _, walk⟩ :=
    LiftLiteral.lift_all_start_run run
  have entryRows : ∃ bid, initialized.blocks.val =
      [{ id := bid, params := alloc.vec.Vec.new ssa.ValId, instrs := alloc.vec.Vec.new ssa.SsaInstr,
         term := ssa.SsaTerm.Unreachable }] := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    unfold FnLift.new_block at allocated
    simp only [lift, bind_ok] at allocated
    obtain ⟨eb, pushed, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
    exact ⟨_, by simpa [blocksEmpty] using push_ok _ _ _ pushed⟩
  have paramsBlocks : params.blocks = initialized.blocks := by
    unfold FnLift.lift_all_loop0 at arguments
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
        FnLift.lift_all_loop0.body c.1 c.2.1 c.2.2)
      (invariant := fun c => c.1.blocks = initialized.blocks)
      (property := fun out => ∀ f n, out = LiftLiteral.entryParameters f n → f.blocks = initialized.blocks)
      rfl ?_ _ arguments params args rfl
    rintro ⟨c, n, i⟩ hc out step
    dsimp only at hc step
    unfold FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, a⟩, fresh, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      change (a.blocks = initialized.blocks)
      rw [(LiftStartParams.new_val_shape fresh).1]; exact hc
    · obtain rfl := Result.ok_injective step
      intro f n' eq
      simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at eq
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rowsEq, -⟩ := eq
      exact rowsEq.symm.trans hc
  have beforeOk : DirectRowsOk direct made before.blocks.val := by
    unfold LiftLiteral.installEntryParams at installed
    obtain ⟨copied, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨row, put⟩, opened, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨inside, rowEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := Result.ok_injective installed
    have initOk : DirectRowsOk direct made params.blocks.val := by
      obtain ⟨bid, hrows⟩ := entryRows
      rw [paramsBlocks, hrows]
      intro k blk atK
      cases k with
      | zero => simp at atK; subst atK; exact ⟨by simp, by trivial⟩
      | succ k => simp at atK
    change DirectRowsOk direct made (params.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    have rowFound : params.blocks.val[(UScalar.cast .Usize entry).val]? = some row := by
      rw [rowEq]; exact List.getElem?_eq_getElem inside
    exact LiftNarrowCall.rows_set_instrs initOk rowFound (initOk _ row rowFound).1 rfl
  have schedOk : DirectRowsOk direct made scheduled.blocks.val := by
    unfold LiftLiteral.entrySchedule FnLift.lift_all_loop1 at planned
    refine LiftEmissionGrowth.post_loop
      (body := fun c => FnLift.lift_all_loop1.body _ _ c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1
        c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (invariant := fun c => DirectRowsOk direct made c.2.2.2.2.2.2.2.2.2.2.1.val)
      (property := fun out => DirectRowsOk direct made out.2.2.2.2.2.2.2.2.2.2.1.val)
      beforeOk ?_ _ planned
    intro c hc out step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨o1, _, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · obtain ⟨⟨id, s1⟩, nbRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨s2, pr, ps⟩, lpRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨sb, put1⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step
        have ok1 : DirectRowsOk direct made s1.blocks.val :=
          Worker.new_block
            { new_lits := c.1, lit_base := c.2.1, fi := c.2.2.1, lay := c.2.2.2.1,
              bstart := c.2.2.2.2.1, bend := c.2.2.2.2.2.1, label_block := c.2.2.2.2.2.2.1,
              effs := c.2.2.2.2.2.2.2.1, entry_state := c.2.2.2.2.2.2.2.2.1,
              live := c.2.2.2.2.2.2.2.2.2.1, blocks := c.2.2.2.2.2.2.2.2.2.2.1,
              val_types := c.2.2.2.2.2.2.2.2.2.2.2.1, ssa_of := c.2.2.2.2.2.2.2.2.2.2.2.2.1,
              param_regs := c.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              regs := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              cur := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hstack := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
            hc (id, s1) nbRun
        have hs2 : s2.blocks = s1.blocks := by
          unfold FnLift.lift_all_loop1_loop0 at lpRun
          refine LiftEmissionGrowth.post_loop
            (body := fun x => FnLift.lift_all_loop1_loop0.body total _ x.1 x.2.1 x.2.2.1 x.2.2.2)
            (invariant := fun x => x.1.blocks = s1.blocks)
            (property := fun o => o.1.blocks = s1.blocks)
            rfl ?_ _ lpRun
          rintro ⟨x0, x1, x2, x3⟩ hx out st
          dsimp only at hx st
          unfold FnLift.lift_all_loop1_loop0.body at st
          split at st
          · obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨bbit, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨⟨self1, pr1, ps1⟩, hbranch, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨r1, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain rfl := Result.ok_injective st
            change self1.blocks = s1.blocks
            split at hbranch
            · obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨⟨_, y⟩, nv, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch)
              rw [(LiftStartParams.new_val_shape nv).1]; exact hx
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch)
              exact hx
          · obtain rfl := Result.ok_injective st
            exact hx
        have ok2 : DirectRowsOk direct made s2.blocks.val := by rw [hs2]; exact ok1
        obtain ⟨ins, sbEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        change DirectRowsOk direct made (s2.blocks.set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        have sbAt := (List.getElem?_eq_getElem ins).trans (congrArg some sbEq.symm)
        exact LiftNarrowCall.rows_set_instrs ok2 sbAt (ok2 _ sb sbAt).1 rfl
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step
        exact hc
    · obtain rfl := Result.ok_injective step
      exact hc
  have startOk : DirectRowsOk direct made start.blocks.val := by
    obtain ⟨blocks', regs', cur', label, target, args', started, _, _, finished⟩ := jump
    simp only [ssa.lift.start_entry, lift, bind_ok] at started
    obtain ⟨⟨erow, eput⟩, eopened, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨einstrs, epushed, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
    unfold Slice.index_mut_usize at eopened
    obtain ⟨picked, read, eopened⟩ := (bind_eq_ok _ _ _).mp eopened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eopened)
    obtain ⟨pickInside, pickEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have pushedOk : DirectRowsOk direct made
        (scheduled.blocks.val.set (UScalar.cast .Usize entry).val { picked with instrs := einstrs }) := by
      have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
        simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
      refine LiftNarrowCall.rows_set_instrs schedOk pickAt ?_ rfl
      intro ins mem
      have eq := push_ok _ _ _ epushed
      rw [eq] at mem
      rcases List.mem_append.mp mem with old | single
      · exact (schedOk _ picked pickAt).1 ins old
      · obtain rfl := List.mem_singleton.mp single
        trivial
    have pushedGood : DGood direct made
        (LiftLiteral.entryWithRegisters scheduled
          (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs })
          regs' (some entry)) := by
      dsimp only [DGood, LiftLiteral.entryWithRegisters]
      change DirectRowsOk direct made (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
        { picked with instrs := einstrs }).val
      rw [Slice.set_val_eq, deref_val]
      exact pushedOk
    exact (LiftNarrowCall.terminate_direct _ (ssa.SsaTerm.Jump target args') (by trivial) pushedGood _ finished).1
  exact (function_emission_direct calls walk).2 startOk fits

/-- Handler-tolerant `lift_function`: every block of the compacted output satisfies `DirectRow`
and `DirectTerm`, with no `hstack = []`, `admitted_not_push`, or `admitted_not_handler` premise. -/
theorem lift_function_direct {prog : beam.BeamProgram} {ctx : ssa.program.ProgCtx}
    {lits : Slice ssa.LitNode} {fid : ssa.FuncId} {f : ssa.SsaFunction}
    {lits' : alloc.vec.Vec ssa.LitNode}
    (calls : ∀ info m mc, ctx.funcs.val[fid.val]? = some info → prog.modules.val[info.module.val]? = some m →
      ctx.mods.val[info.module.val]? = some mc →
      CallsNarrow direct made ⟨alloc.vec.Vec.deref ctx.atoms.names, ctx.extra, m, mc, lits⟩)
    (lifted : ssa.lift.lift_function prog ctx lits fid = ok (core.result.Result.Ok (f, lits'))) :
    ∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val, DirectRow direct made ins) ∧ DirectTerm direct blk.term := by
  obtain ⟨info, m, mc, atInfo, atModule, atMc, _, _, _, _, _, _, _, ready, emitted, prepared, emission,
    compacted, _, _⟩ := LiftFunction.lift_function_emission lifted
  have width : emitted.blocks.val.length < ssa.verify.NONE.val :=
    (LiftFunction.lengths_fit_of_lift_function lifted atInfo atModule atMc prepared emission).2.1
  have fits : emitted.blocks.val.length < 2 ^ 32 := by
    have := ssa.verify.NONE.hBounds
    simp only [UScalarTy.U32_numBits_eq] at this
    omega
  obtain ⟨_, _, _, _, blocksEmpty, _⟩ := LiftF0Split.prepared_frame prepared
  have rows := lift_all_direct blocksEmpty (calls info m mc atInfo atModule atMc) fits emission
  exact LiftNarrowCall.compacted_direct width compacted rows

end BeamcProofs.Sim.BeamToSsa.LiftNarrowRows
