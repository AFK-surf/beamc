/-
# L14: a `move` of a module literal (`move LiteralRef → x`)

The widening's literal move: `move {literal, i} → x_d`. The lifter's read of `LiteralRef i` emits the
constant row of the module literal `lit_map[i]` (`LiftReadPrefix.literal_ref_parts`, no literal is
pushed), whose linked form is `move [constant (programLink.literal lit_map[i])]`
(`LiftReadPrefix.literal_lowered`); that constant is the placement context's literal `i`
(`LiftLiteralSite.placement_literals`, premise `RecordFreeLiterals`). The rest is the shared
constant-move core `LiftF0Sites.move_constant_site`, as for the F0 immediates.

The F0 fragment does not admit `LiteralRef` (`LiftF0Rows.F0Src`); when the narrow switch admits it,
this site joins the F0 `move` family.
-/
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftLiteralSite

namespace BeamcProofs.Top.LiftB0Literal

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftF0Sites

variable {World : Type}

/-- **L14: `move {literal, i} → x_d` at a placement**, a literal move of the context's literal `i`. -/
theorem move_literal_ref (consts : ConstInputs) (uniqueIds : UniqueIds) (placementFits : PlacementFits)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : Setting runtime core real lifted folded)
    (recordFree : LiftLiteralValue.RecordFreeLiterals real.beam)
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {i d : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode16 : ins.opcode = 64#u16)
    (args : ins.args.val = [.LiteralRef i, .XReg d]) (small : d.val < 1024)
    (dstRange : (Register.x d).inRange site.state)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    {value : FullVal} (resolved : site.context.literals[i.val]? = some (some value))
    (fetched : folded.fetch s.frame.point = some (.reference (.exec .move [.lit value] [d.val]))) :
    LocalStepSite runtime folded lifted s t site (some 1) := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, a', b', id, readState, aAt, _, read, _⟩ := move_parts found opcode16 dispatch
  have aEq : a' = .LiteralRef i := Result.ok_injective
    (aAt.symm.trans (LiftRegisters.indexed_of_getElem? ins.args 0#usize _ (by simp [args])))
  subst aEq
  obtain ⟨root, mapped, _⟩ := LiftReadPrefix.literal_ref_parts read
  have linked := LiftLiteralSite.placement_literals setting site recordFree mapped resolved
  exact move_constant_site site setting.links (uniqueIds core real)
    (placementFits runtime core real lifted folded s.frame t.frame setting site)
    (consts.valuesFit runtime core real lifted folded s.frame t.frame setting site)
    (consts.bound runtime core real lifted folded s.frame t.frame setting site) stopAt within
    (consts.kept runtime core real lifted folded s.frame t.frame setting site stop stopAt within)
    found opcode16 (dst := .x d) args ⟨Or.inl small, by omega⟩ dstRange offset (constant := .Literal root)
    (fun _ _ again => by
      obtain ⟨root', mapped', emitted⟩ := LiftReadPrefix.literal_ref_parts again
      rw [mapped] at mapped'
      obtain rfl := Option.some.inj mapped'
      exact emitted)
    (fun _ _ built typed => by
      simp only [ssa.lift.constant_instr] at built
      obtain rfl := (Result.ok_injective built).symm
      exact LiftReadPrefix.literal_lowered typed linked)
    fetched

end BeamcProofs.Top.LiftB0Literal
