import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! Every block `split_blocks` records starts at a label instruction. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftSplitLabels

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every recorded block start is a label instruction of the module. -/
def AtLabels (code : alloc.vec.Vec beam.BeamInstr) (starts : alloc.vec.Vec Usize) : Prop :=
  ∀ p ∈ starts.val, ∃ ins, code.val[p.val]? = some ins ∧ ins.opcode = beam.opcodes.OP_LABEL

/-- Splitting a function from no blocks records only label instructions as
block starts. -/
theorem split_labels {self after : FnLift} {input : LiftInput} (empty : self.bstart.val = [])
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) : AtLabels input.m.code after.bstart := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, labels⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  change AtLabels input.m.code starts
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (c : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    AtLabels input.m.code c.1
  let Post (o : core.result.Result Unit CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop := AtLabels input.m.code o.2.1
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _ ?_ loopRun
  · rintro ⟨cur, ends', labels', i⟩ next held step
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · rename_i isLabel
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨pushed, push, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro p member
        change p ∈ pushed.val at member
        rw [BeamcProofs.Ssa.push_ok _ _ _ push] at member
        rcases List.mem_append.mp member with old | new
        · exact held p old
        · obtain rfl := List.mem_singleton.mp new
          obtain ⟨inside, found⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ biAt
          exact ⟨bi, by rw [List.getElem?_eq_getElem inside, found], isLabel⟩
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact held
    · cases Result.ok_injective step
  · rintro ⟨cur, ends', labels', i⟩ final held step
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact held
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held
  · intro p member
    change p ∈ self.bstart.val at member
    simp [empty] at member

end BeamcProofs.Sim.BeamToSsa.LiftSplitLabels
