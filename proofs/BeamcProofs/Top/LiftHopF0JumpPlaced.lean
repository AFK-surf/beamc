/-
**`JUMP-PLACED-F0` (Front C).** The placed sites of the three inert F0 opcodes. Under
`F0NoFallthrough` a placement stands strictly inside its block (`FramePlacement.before_stop`), so:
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

/-- **`JUMP-PLACED-F0`.** -/
theorem jumpPlacedF0_of (line : LinePlacedF0) : JumpPlacedF0 := by
  intro World runtime core _ real lifted folded s t ins setting allowed noFall site code op fetched agree
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  have member := placement_module_mem setting site
  have codeF0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftF0Rows.F0Instr ins := allowed _ member
  have within := site.before_stop stopAt (noFall _ member)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at op
  rcases op with isLabel | isEnd | isLine
  · have opcode : ins.opcode = 1#u16 := UScalar.eq_of_val_eq (by rw [isLabel]; rfl)
    obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
    have offsets := moduleContext_offsets ctxRun
    have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
      (List.getElem?_eq_some_iff.mp code).1
    have pcEq : s.frame.point.pc = site.bytecode.val := by
      have pc := site.sourcePc
      rw [offsets, f0_offsets codeF0 (by omega)] at pc
      exact (Option.some.inj pc).symm
    have next : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := by
      rw [offsets, f0_offsets codeF0 (by omega), pcEq]
    exact ⟨none, .placed site (.label code opcode fetched stopAt within next)⟩
  · exfalso
    obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
    exact LiftF0Rows.int_code_end_fails code (UScalar.eq_of_val_eq (by rw [isEnd]; rfl)) dispatch
  · exact line runtime core real lifted folded s t ins stop setting allowed site code isLine stopAt within
      fetched agree

end BeamcProofs.Top.LiftHopGeneric
