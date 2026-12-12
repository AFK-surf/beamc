/-
# The `line` (153) site of the narrow lift hop (`LinePlacedF0`)

`lift_metadata` lifts `line Index` to `Line l` when the index names a positive line, and to nothing
otherwise; the linker lowers `Line` to the silent `discard []` (`CoreToFullSsa.instr`). The source
is `jump (pc + 1)`. The two dispatch outcomes are the `LocalStepSite` constructors `lineDiscard`
and `inert`.
-/
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit

namespace BeamcProofs.Top.LiftLineSite

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows

/-- **The `line` dispatch:** it skips nothing and either leaves the state or appends one `Line`. -/
theorem line_dispatch {state : FnLift} {input : LiftInput} {index block : Usize}
    {ins : beam.BeamInstr} (bytecode : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 153#u16) {skip : Usize} {after : FnLift}
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ (after = state ∨ ∃ l, FnLift.emit state (.Line l) = ok after) := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have same : ins' = ins := by
    have h := List.getElem?_eq_getElem inside
    rw [← insEq] at h
    exact Option.some.inj (h.symm.trans bytecode)
  subst same
  rw [opcode] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hmeta : r = .Ok () ∧ (s1 = state ∨ ∃ l, FnLift.emit state (.Line l) = ok s1) := by
    unfold FnLift.lift_metadata at metaRun
    reduce_at metaRun
    obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
    obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
    obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
    split at metaRun
    · dsimp only at metaRun
      split at metaRun
      · obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
        split at metaRun
        · obtain ⟨s2, emitRun, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
          exact ⟨rfl, .inr ⟨_, emitRun⟩⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
          exact ⟨rfl, .inl rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
        exact ⟨rfl, .inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
      exact ⟨rfl, .inl rfl⟩
  obtain ⟨rfl, hs1⟩ := hmeta
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  obtain rfl := Result.ok_injective cfRun
  reduce_at run
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨(core.result.Result.Ok.inj h1).symm, hs1⟩

end BeamcProofs.Top.LiftLineSite
