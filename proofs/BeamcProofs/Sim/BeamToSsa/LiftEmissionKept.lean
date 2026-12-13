import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftStartParams

/-!
**What a live emission cursor keeps until the function is done** (`READ-KEPT`).

The emitter only appends value types (`new_val`) and literal nodes (`push_lit`), so every state on
the emission schedule has prefixes of the final state's `val_types` and `new_lits`
(`LiftEmissionGrowth.Keeps.types` / `.lits`, carried by `Grows`). The installed function's value
types are the final state's (`LinkedLift.types`). A family that runs its dispatch from a read state
to the end of the instruction (`Grows readState after`) gets `read_prefix`'s `typesPrefix` /
`litsKept` from `kept_of_grows`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- A live emission cursor's value types and literal nodes are prefixes of the final state's. -/
theorem LinkedLift.emitsIn_kept {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    state.val_types.val <+: lifted.emitted.val_types.val ∧ state.new_lits.val <+: lifted.emitted.new_lits.val := by
  obtain ⟨_, _, _, _, _, _, _, _, suffix, _, _, after, last⟩ := emission
  have walked := LiftEmissionGrowth.emission_steps_grow after
  have closed := LiftEmissionGrowth.block_finish_grows last
  have rest := LiftEmissionGrowth.function_steps_kept suffix
  exact ⟨walked.types.trans (closed.types.trans rest.1), walked.lits.trans (closed.lits.trans rest.2)⟩

/-- `read_prefix`'s `typesPrefix` / `litsKept` for a read state that the rest of the instruction's
dispatch grows into a live cursor of the schedule (`Grows readState after`, `emitsIn … after`). -/
theorem LinkedLift.kept_of_grows {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {readState after : FnLift} (grown : LiftEmissionGrowth.Grows readState after)
    (emission : lifted.emitsIn block index after) :
    readState.val_types.val <+: f.val_types.val ∧ readState.new_lits.val <+: lifted.emitted.new_lits.val := by
  obtain ⟨types, lits⟩ := lifted.emitsIn_kept emission
  refine ⟨?_, grown.lits.trans lits⟩
  rw [lifted.types]
  exact grown.types.trans types

/-- A value-type list that is a prefix of the installed function's fits `u32` (`LinkedLift.fits`). -/
theorem LinkedLift.values_fit {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {types : List ssa.ValType} (kept : types <+: f.val_types.val) : types.length < 2 ^ 32 := by
  have le := kept.length_le
  rw [lifted.types] at le
  have := lifted.fits.1
  omega

/-- Each value type of a prefix of the installed function's types is the function's. -/
theorem types_kept_of_prefix {types whole : List ssa.ValType} (kept : types <+: whole) :
    ∀ (id : ssa.ValId) (ty : ssa.ValType), types[id.val]? = some ty → whole[id.val]? = some ty := by
  intro id ty found
  obtain ⟨rest, eq⟩ := kept
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
  exact found

/-- **`READ-BIND-ALLOC`.** At a live emission cursor every SSA id bound to a register is already
allocated: a block start binds only the parameters of an existing row, which are allocated
(`LinkedLift.startNamed`, kept along the schedule), and the in-block walk keeps register names
below the allocation count (`Grows.names` with floor 0). -/
theorem LinkedLift.emitsIn_bindings {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LinkedLift core f)
    {block index : Usize} {state : FnLift} (emission : lifted.emitsIn block index state) :
    ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) → id.val < state.val_types.val.length := by
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := emission
  obtain ⟨_, values, rows⟩ := LiftEmissionGrowth.function_steps_grow path
  have params : LiftLiteral.ParamsBelow blockIn := lifted.startNamed.grow rows values
  obtain ⟨_, sameTypes, _, row, member, bound⟩ := LiftEmissionGrowth.block_start_fields started
  have entry : LiftEmissionGrowth.Names 0 (LiftEmissionGrowth.count start.1) start.1.regs.val := by
    intro i id found
    have := params row member id (bound i id found)
    simp only [LiftEmissionGrowth.count, sameTypes, Nat.zero_max]
    exact this
  intro i id found
  have := (LiftEmissionGrowth.emission_steps_grow before).names 0 entry i id found
  simpa only [LiftEmissionGrowth.count, Nat.zero_max] using this

end BeamcProofs.Sim.BeamToSsa.LiftMixed
