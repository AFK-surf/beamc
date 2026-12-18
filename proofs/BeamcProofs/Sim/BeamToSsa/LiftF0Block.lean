import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin

/-! One block of an F0 function: its instructions and its fall-through jump keep F0 rows. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOut RowsOk)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- Clearing the registers leaves every other field. -/
theorem clear_regs (self : FnLift) :
    Post (FnLift.lift_block_loop0 self 0#usize) (fun out => ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      out = (self.new_lits, self.lit_base, self.fi, self.lay, self.bstart, self.bend, self.label_block, self.effs,
        self.entry_state, self.live, self.blocks, self.val_types, self.ssa_of, self.param_regs, regs)) := by
  unfold FnLift.lift_block_loop0
  refine LiftEmissionGrowth.post_loop
    (body := fun cursor => FnLift.lift_block_loop0.body cursor.1 cursor.2)
    (invariant := fun (cursor : FnLift × Usize) => cursor.1 = { self with regs := cursor.1.regs }) rfl ?_
  rintro ⟨current, r⟩ same step stepped
  change current = { self with regs := current.regs } at same
  unfold FnLift.lift_block_loop0.body at stepped
  dsimp only at stepped
  split at stepped
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain rfl := Result.ok_injective stepped
    change { current with regs := _ } = _
    rw [same]
  · obtain rfl := Result.ok_injective stepped
    refine ⟨current.regs, ?_⟩
    rw [same]

/-- Closing the open row with an allowed terminator through `FnLift.terminate`. -/
theorem terminate_good (t : FnLift) (term : ssa.SsaTerm) (good : Good direct made t)
    (allowed : F0TermOut direct term) :
    Post (FnLift.terminate t term) (fun out => Good direct made out ∧ Frame t out) := by
  intro out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact ⟨(close_steps good term allowed finRun).1, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The facts the lifter's block loop needs. -/
structure BlockFacts (direct made : ssa.FuncId → Nat → Prop) (input : LiftInput) (state : FnLift) : Prop where
  code : ∀ ins ∈ input.m.code.val, LiftAdmit.Admitted ins
  calls : CallsDirect direct made input
  /-- The handler analysis recorded no handler at any block entry (F0 code has no `try`/`catch`). -/
  noHandlers : ∀ (k : Nat) st, state.entry_state.val[k]? = some (some st) → st.val = []

/-- No admitted opcode opens or closes a handler (`try` / `catch` and their ends): an opcode-only
fact, `decide` on each admitted opcode. -/
theorem admitted_not_handler {ins : beam.BeamInstr} (h : LiftAdmit.Admitted ins) :
    LiftEffectFields.handlerOpcode ins.opcode = false := by
  obtain ⟨n62, n63, n104, n105, n106, n136⟩ := h.opcode_not_handler
  have val : ∀ n : Nat, n < 2 ^ 16 → ins.opcode.bv = BitVec.ofNat 16 n → ins.opcode.val = n := by
    intro n small e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    change ins.opcode.bv.toNat = n
    rw [this, Nat.mod_eq_of_lt small]
  simp only [LiftEffectFields.handlerOpcode, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨⟨fun e => n62 (val 62 (by decide) e), fun e => n63 (val 63 (by decide) e)⟩,
    fun e => n104 (val 104 (by decide) e)⟩, fun e => n105 (val 105 (by decide) e)⟩,
    fun e => n106 (val 106 (by decide) e)⟩, fun e => n136 (val 136 (by decide) e)⟩

/-- An F0 instruction opens or closes no handler: the dispatcher keeps the handler stack. -/
theorem f0_keeps_stack {state after : FnLift} {input : LiftInput} {index block : Usize}
    {out : core.result.Result Usize CompileError} (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Admitted ins)
    (run : FnLift.lift_instr state input index block = ok (out, after)) : after.hstack = state.hstack := by
  have run' := run
  unfold FnLift.lift_instr at run'
  obtain ⟨ins, indexed, _⟩ := (bind_eq_ok _ _ _).mp run'
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have atIndex : input.m.code.val[index.val]? = some ins := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  exact LiftHandlerStack.dispatch_keeps_stack atIndex
    (admitted_not_handler (code ins (insEq ▸ List.getElem_mem inside))) run

set_option hygiene false in
/-- The fall-through jump to the next block, in either position of the loop body. -/
scoped macro "fall_through" : tactic => `(tactic| (
  obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
  have nextVal := add1_ok _ _ i2Run
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
    exact ⟨kept, frame⟩
  · obtain ⟨nextId, nextRun, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨kept, frame⟩
    · rename_i present
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      rcases r with args | _
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨jumpId, jumpRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨t1, termRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        obtain ⟨goodOut, frameOut⟩ := terminate_good current _ kept (by trivial) t1 termRun
        exact ⟨goodOut, frame.trans frameOut⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩))

/-- Lifting one block keeps the rows good and the frame. -/
theorem lift_block_f0 (self : FnLift) (input : LiftInput) (b : Usize)
    (good : Good direct made self) (facts : BlockFacts direct made input self) :
    Post (FnLift.lift_block self input b) (fun out => Good direct made out.2 ∧ Frame self out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_block at run
  obtain ⟨fields, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, rfl⟩ := clear_regs self _ clearRun
  obtain ⟨i1, i1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨o, oRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨st, stRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have stEmpty : st.val = [] := by
    obtain ⟨oInside, oEq⟩ := vidx_ok _ _ _ oRun
    cases o with
    | none =>
      obtain rfl := Result.ok_injective stRun
      rfl
    | some recorded =>
      simp only [LiftHandlerOrigin.clone_rows] at stRun
      obtain rfl := Result.ok_injective stRun
      exact facts.noHandlers b.val _ (by rw [oEq]; exact List.getElem?_eq_getElem oInside)
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (cursor : FnLift × Usize) => Good direct made cursor.1 ∧ Frame self cursor.1 ∧ cursor.1.hstack.val = [])
    (fun (out : core.result.Result Unit CompileError × FnLift) => Good direct made out.2 ∧ Frame self out.2)
    ?_ ?_ _ _ ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, stEmpty⟩ run
  · rintro ⟨current, i⟩ next ⟨kept, frame, noHandler⟩ step
    simp only [FnLift.lift_block_loop2.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨⟨r, t1⟩, instrRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have lifted := lift_instr_f0 current _ i b facts.code facts.calls kept noHandler _ instrRun
        obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases r with consumed | _
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          refine ⟨lifted.1, frame.trans lifted.2, ?_⟩
          rw [f0_keeps_stack facts.code instrRun]; exact noHandler
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · cases Result.ok_injective step
    · split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
            · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
              cases Result.ok_injective step
      · cases Result.ok_injective step
  · rintro ⟨current, i⟩ out ⟨kept, frame, noHandler⟩ step
    simp only [FnLift.lift_block_loop2.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨⟨r, t1⟩, instrRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have lifted := lift_instr_f0 current _ i b facts.code facts.calls kept noHandler _ instrRun
        obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases r with consumed | _
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact ⟨lifted.1, frame.trans lifted.2⟩
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩
    · split at step
      · fall_through
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
