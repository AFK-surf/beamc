/-
**`JUMP-PLACED-F0` (Front C).** The placed sites of the three inert F0 opcodes (assembled in
`Top/LiftHopF0AtStop.lean`, `jumpPlacedF0_of`). Strictly inside its block:
`label` is `LocalStepSite.label` (F0 offsets are the identity); `int_code_end` is never placed (the
emitter refuses it, yet the placement's block dispatches it); `line` is C2's `LinePlacedF0`.
-/
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftHopF0Fallthrough
import BeamcProofs.Top.LiftHopF0EntryAgree

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)

/-- The emitter refuses `int_code_end`. -/
theorem int_code_end_fails {s after : FnLift} {input : LiftInput} {idx b skip : Usize}
    {ins : beam.BeamInstr} (atIdx : input.m.code.val[idx.val]? = some ins) (h : ins.opcode = 3#u16)
    (run : FnLift.lift_instr s input idx b = ok (.Ok skip, after)) : False := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have same : ins' = ins := by
    rw [insEq]; exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atIdx)
  subst same
  rw [h] at run
  reduce_at run
  repeat' (first
    | (rw [BeamcProofs.Ssa.bind_eq_ok] at run; obtain ⟨_, _, run⟩ := run)
    | split at run
    | dsimp only at run)
  all_goals (cases Result.ok_injective run)

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift)

/-- A placement's block has a recorded end. -/
theorem FramePlacement.stop_exists {core : ssa.SsaProgram} [ProgOf core] {s t : BeamcProofs.Spec.FullMachine.Frame}
    (site : FramePlacement core s t) : ∃ stop, site.state.bend.val[site.block.val]? = some stop := by
  obtain ⟨_, _, _, _, finish, _, _, _, _, _, _, rest, last⟩ := site.emission
  have bounds := LiftBoundsFields.emission_bounds rest
  change (finish.1.bstart, finish.1.bend, finish.1.label_block, finish.1.lit_base) =
    (site.state.bstart, site.state.bend, site.state.label_block, site.state.lit_base) at bounds
  have endsEq : finish.1.bend = site.state.bend := congrArg (fun x => x.2.1) bounds
  unfold FnLift.lift_block_loop2.body at last
  obtain ⟨stop, hstop, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp last
  obtain ⟨inside, stopEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstop
  refine ⟨stop, ?_⟩
  rw [← endsEq, stopEq]
  exact List.getElem?_eq_getElem inside

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **Named input `LINE-PLACED-F0` (C2, due 12-13 18:00).** A placement strictly inside its block on a
`line` instruction, fetching `jump (pc + 1)`, is a continuing site. -/
def LinePlacedF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr) (stop : Usize),
    Setting runtime core real lifted folded → F0Only real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 153 →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
    LiftMixed.StatesAgree core lifted s t →
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

end BeamcProofs.Top.LiftHopGeneric
