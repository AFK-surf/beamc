import BeamcProofs.Sim.BeamToSsa.LiftF0Emit

/-! One block of an F0 function: its instructions keep F0 rows, its fall-through
jump never enters block 0's row, and only block 0 raises. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOk RowsOk)

variable {direct : ssa.FuncId → Nat → Prop}

theorem usize_add_val {x y z : Usize} (run : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [run] at this
  simp at this
  exact this.2.1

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
theorem terminate_good {avoid rows : Nat} (t : FnLift) (term : ssa.SsaTerm) (good : Good direct avoid rows t)
    (allowed : ∀ c, t.cur = some c → F0TermOk direct avoid c.val term) :
    Post (FnLift.terminate t term) (fun out => Good direct avoid rows out ∧ Frame t out) := by
  intro out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  exact ⟨(close_steps good term allowed finRun).1, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The block-0 facts the lifter's block loop needs. -/
structure BlockFacts (direct : ssa.FuncId → Nat → Prop) (avoid : Nat) (input : LiftInput) (state : FnLift) (b : Usize) : Prop where
  code : ∀ ins ∈ input.m.code.val, F0Instr ins
  calls : CallsDirect direct input
  zero : ∀ x, state.ssa_of.val[0]? = some x → x.val = avoid
  others : ∀ (k : Nat) x, 1 ≤ k → state.ssa_of.val[k]? = some x → x ≠ ssa.program.NONE → x.val ≠ avoid
  noInfo : 1 ≤ b.val → ∀ (i : Nat) (p q : Usize) ins, state.bstart.val[b.val]? = some p →
    state.bend.val[b.val]? = some q → p.val < i → i < q.val → input.m.code.val[i]? = some ins →
    ins.opcode ≠ 2#u16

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
        have same : nextId = jumpId := Result.ok_injective (nextRun.symm.trans jumpRun)
        subst same
        obtain ⟨nextInside, nextEq⟩ := vidx_ok _ _ _ nextRun
        have target : nextId.val ≠ avoid := by
          refine others i2.val nextId (by omega) ?_ present
          rw [← frame.1, nextEq]; exact List.getElem?_eq_getElem nextInside
        obtain ⟨goodOut, frameOut⟩ := terminate_good current _ kept (fun _ _ => by exact target) t1 termRun
        exact ⟨goodOut, frame.trans frameOut⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩))

/-- Lifting one block keeps the rows good and the frame. -/
theorem lift_block_f0 {avoid rows : Nat} (self : FnLift) (input : LiftInput) (b : Usize)
    (good : Good direct avoid rows self) (facts : BlockFacts direct avoid input self b) :
    Post (FnLift.lift_block self input b) (fun out => Good direct avoid rows out.2 ∧ Frame self out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_block at run
  obtain ⟨fields, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨regs, rfl⟩ := clear_regs self _ clearRun
  obtain ⟨i1, i1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i3, i3Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i4, i4Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i5, i5Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have startVal := add1_ok _ _ i5Run
  obtain ⟨i3Inside, i3Eq⟩ := vidx_ok _ _ _ i3Run
  obtain ⟨i4Inside, i4Eq⟩ := vidx_ok _ _ _ i4Run
  -- the open row may raise only in block 0
  have raiseOk : ∀ (i : Nat) (q : Usize) ins, self.bend.val[b.val]? = some q → i4.val < i → i < q.val →
      input.m.code.val[i]? = some ins → ins.opcode = 2#u16 → i3.val = avoid := by
    intro i q ins atQ low high atIns isInfo
    by_cases first : b.val = 0
    · refine facts.zero i3 ?_
      rw [← first, i3Eq]; exact List.getElem?_eq_getElem i3Inside
    · exact absurd isInfo (facts.noInfo (by omega) i i4 q ins
        (by rw [i4Eq]; exact List.getElem?_eq_getElem i4Inside) atQ low high atIns)
  have others := facts.others
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (cursor : FnLift × Usize) => Good direct avoid rows cursor.1 ∧ Frame self cursor.1 ∧
      (cursor.1.cur = none ∨ cursor.1.cur = some i3) ∧ i4.val < cursor.2.val)
    (fun (out : core.result.Result Unit CompileError × FnLift) => Good direct avoid rows out.2 ∧ Frame self out.2)
    ?_ ?_ _ _ ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr rfl, by show i4.val < i5.val; omega⟩ run
  · rintro ⟨current, i⟩ next ⟨kept, frame, opened, low⟩ step
    change i4.val < i.val at low
    simp only [FnLift.lift_block_loop2.body] at step
    obtain ⟨q, qRun, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨qInside, qEq⟩ := vidx_ok _ _ _ qRun
    split at step
    · rename_i high
      split at step
      · obtain ⟨⟨r, t1⟩, instrRun, step⟩ := (bind_eq_ok _ _ _).mp step
        have lifted := lift_instr_f0 current _ i b facts.code facts.calls kept (fun ins atIns isInfo c isOpen => by
          rcases opened with closed | atI3
          · rw [closed] at isOpen; cases isOpen
          · rw [atI3] at isOpen
            obtain rfl := Option.some.inj isOpen
            exact raiseOk i.val q ins (by rw [← frame.2.2.1, qEq]; exact List.getElem?_eq_getElem qInside)
              low (by scalar_tac) atIns isInfo) _ instrRun
        obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
        rcases r with consumed | _
        · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          reduce_at step
          obtain ⟨i2, i2Run, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i3', i3Run', step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          have grow := usize_add_val i3Run'
          refine ⟨lifted.1, frame.trans lifted.2.1, ?_, by show i4.val < i3'.val; omega⟩
          rcases lifted.2.2 with closed | same
          · exact .inl closed
          · rw [same]; exact opened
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
  · rintro ⟨current, i⟩ out ⟨kept, frame, opened, low⟩ step
    change i4.val < i.val at low
    simp only [FnLift.lift_block_loop2.body] at step
    obtain ⟨q, qRun, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨⟨r, t1⟩, instrRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨qInside, qEq⟩ := vidx_ok _ _ _ qRun
        rename_i high _
        have lifted := lift_instr_f0 current _ i b facts.code facts.calls kept (fun ins atIns isInfo c isOpen => by
          rcases opened with closed | atI3
          · rw [closed] at isOpen; cases isOpen
          · rw [atI3] at isOpen
            obtain rfl := Option.some.inj isOpen
            exact raiseOk i.val q ins (by rw [← frame.2.2.1, qEq]; exact List.getElem?_eq_getElem qInside)
              low (by scalar_tac) atIns isInfo) _ instrRun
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
          exact ⟨lifted.1, frame.trans lifted.2.1⟩
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩
    · split at step
      · fall_through
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨kept, frame⟩

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
