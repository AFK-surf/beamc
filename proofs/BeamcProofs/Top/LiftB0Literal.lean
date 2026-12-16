/-
# L14: a `move` of a module literal (`move LiteralRef → x`)

The widening's literal move: `move {literal, i} → x_d`. The lifter's read of `LiteralRef i` emits the
constant row of the module literal `lit_map[i]` (`LiftReadPrefix.literal_ref_parts`, no literal is
pushed), whose linked form is `move [constant (programLink.literal lit_map[i])]`
(`LiftReadPrefix.literal_lowered`); that constant is the placement context's literal `i`
(`LiftLiteralSite.placement_literals`, premise `RecordFreeLiterals`). The rest is the shared
constant-move core `LiftF0Sites.move_constant_site`, as for the F0 immediates.

The literal-move switch admits `LiteralRef` (`LiftF0Rows.F0Src`): `move_literal_ref_f0` is this site
in the F0 hop, the `LiteralRef` branch of `LiftAdmitPlaced.placed_move`.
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
    found opcode16 args small dstRange offset (constant := .Literal root)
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

/-- **L14 in the F0 hop** (the literal-move switch): a placed `move {literal, i} → dst` of an
admitted program, from the hop's inputs (`F0Inputs`, `ConstInputs`) and the narrow check's
record-free literals, is a continuing site, as `LiftF0Sites.move_literal_f0` is for the immediates. -/
theorem move_literal_ref_f0 (inputs : F0Inputs) (consts : ConstInputs)
    {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (recordFree : LiftLiteralValue.RecordFreeLiterals real.beam)
    (site : FramePlacement core s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some instruction)
    {ins : beam.BeamInstr} {i : U32} {b : beam.BeamArg} {src : FullBeam.Src} {dst : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 64)
    (args : ins.args.val = [.LiteralRef i, b]) (srcOk : site.context.src (.LiteralRef i) = some src)
    (dstOk : Frontend.register b = some dst)
    (lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins =
      some [.reference (.exec .move [src] [dst])])
    (isMove : instruction = .reference (.exec .move [src] [dst])) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
  have regs := inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
  have dstBelow : RegisterBelow site.state.lay b := regs b (by simp [args])
  have noY := inputs.noY runtime core real lifted folded s.frame t.frame setting allowed site
  rcases register_dst dstOk with ⟨d, rfl, small, rfl⟩ | ⟨d, rfl, _, rfl⟩ | ⟨d, isY, ty, rfl⟩
  rotate_left
  · exfalso
    simp only [RegisterBelow, noY] at dstBelow
    omega
  · exact absurd rfl (inputs.dstPlain runtime core real lifted folded s.frame t.frame ins _ _ setting allowed
      site found opcode args d isY ty)
  have dstRange : (Register.x d).inRange site.state := dstBelow
  -- the source is the context's literal `i`
  obtain ⟨value, rfl, resolved⟩ : ∃ value, src = .lit value ∧
      site.context.literals[i.val]? = some (some value) := by
    have e : site.context.src (.LiteralRef i) = (Frontend.immediate site.context.link site.context.module
        site.context.literals (.LiteralRef i)).map FullBeam.Src.lit := by
      simp [Frontend.Context.src, Frontend.source, Frontend.register]
    rw [e] at srcOk
    obtain ⟨value, imm, rfl⟩ := Option.map_eq_some_iff.mp srcOk
    exact ⟨value, rfl, Frontend.literalValue_resolves imm⟩
  rw [isMove] at fetched
  exact ⟨some 1, .placed site (move_literal_ref consts inputs.uniqueIds inputs.fits setting recordFree site
    found opcode16 args small dstRange stopAt within offset resolved fetched)⟩

end BeamcProofs.Top.LiftB0Literal
