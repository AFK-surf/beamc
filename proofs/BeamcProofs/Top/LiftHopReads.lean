/-
**`placement_reads`: what `read_prefix` takes at a placed dispatch, from two named program facts.**

A G4 family that simulates the production dispatch `lift_instr` at a placement (`FramePlacement`,
cursor inside its block) needs `read_prefix`'s program-level inputs at the dispatch's final state
`after` (`PlacedReads`). All but two are theorems of the emission schedule:

* `lits`, `types`, `valuesFit`: the dispatch's successor cursor is live (`emitsIn_successor`), so its
  literal nodes and value types are prefixes of the final ones (`READ-KEPT`, `emitsIn_kept`) and the
  value count fits `u32` (`READ-WIDTH`, `LinkedLift.fits`);
* `litsFit`: `LinkedLift.fits` (`READ-WIDTH`).

The rest are statements about every placement of a real lifter output:

* `linked` — its atom and literal maps, `PlacementImmediates` (`READ-IMM-LINK`, C3); its pushed
  literals are the placement's linked lift's `LinkedLift.pushed` (`LINKED-PUSHED`);
* `inRange` — G3b `RegistersBelow` (`READ-REG-RANGE`, Front C), of which `ArgInRange` is the
  X/Y part.
-/
import BeamcProofs.Top.LiftReadPrefix
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftEmissionKept

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcCore.Lift.ssa.lift (FnLift)

namespace LiftHopGeneric

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The final state of an in-block dispatch keeps prefixes of the installed function's value types
and of the emitted literal nodes: its successor cursor is live (`emitsIn_successor`). -/
theorem dispatch_kept {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {f : ssa.SsaFunction} (lifted : LiftMixed.LinkedLift core f)
    {block index skip : Usize} {state after : FnLift} {current : U32} {stop : Usize}
    (emission : lifted.emitsIn block index state) (active : state.cur = some current)
    (stopAt : state.bend.val[block.val]? = some stop) (within : index < stop)
    (dispatch : FnLift.lift_instr state lifted.input index block = ok (.Ok skip, after)) :
    after.val_types.val <+: f.val_types.val ∧ after.new_lits.val <+: lifted.emitted.new_lits.val := by
  obtain ⟨_, _, next⟩ := lifted.emitsIn_successor emission active stopAt within dispatch
  obtain ⟨types, lits⟩ := lifted.emitsIn_kept next
  exact ⟨lifted.types ▸ types, lits⟩

/-- G3b's `RegisterBelow` bounds the X and Y operands as `ArgInRange` does (and F registers too). -/
theorem argInRange_of_registerBelow {state : FnLift} {arg : beam.BeamArg}
    (below : RegisterBelow state.lay arg) : LiftReadPrefix.ArgInRange state arg := by
  cases arg <;> first | exact below | trivial

/-- `read_prefix`'s program-level inputs at one placed dispatch (`after` its final state). -/
structure PlacedReads {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    (after : FnLift) : Prop where
  linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted
  litsFit : site.lifted.emitted.new_lits.val.length < 2 ^ 32
  inRange : ∀ ins arg, site.lifted.input.m.code.val[site.bytecode.val]? = some ins → arg ∈ ins.args.val →
    LiftReadPrefix.ArgInRange site.state arg
  lits : after.new_lits.val <+: site.lifted.emitted.new_lits.val
  types : ∀ (id : ssa.ValId) (ty : ssa.ValType), after.val_types.val[id.val]? = some ty →
    site.fn.val_types.val[id.val]? = some ty
  valuesFit : after.val_types.val.length < 2 ^ 32

/-- **`READ-IMM-LINK` (C3).** At every placement of a real lifter output, the function's atom and
literal maps agree with the reference link (`ImmediatesLinked.atoms` / `.literals`; the pushed
literals are `LinkedLift.pushed`, `LINKED-PUSHED`). -/
def PlacementImmediates : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    (∀ (i : Nat) (g : U32), site.lifted.input.mc.atom_map.val[i]? = some g →
      Frontend.atomId site.context.link site.context.module i = some g.val) ∧
    (∀ (i : Nat) (id : U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
      site.context.literals[i]? = some (some v) → (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v)

/-- **`placement_reads`.** At a placed in-block dispatch, `read_prefix`'s program-level inputs hold,
given `READ-IMM-LINK` (`PlacementImmediates`) and `READ-REG-RANGE` (G3b `RegistersBelow`); the
pushed literals are the placement's `LinkedLift.pushed`. -/
theorem placement_reads (immediates : PlacementImmediates) (registers : RegistersBelow)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (site : LiftMixed.FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after)) :
    PlacedReads site after := by
  obtain ⟨types, lits⟩ := dispatch_kept site.lifted site.emission site.active stopAt within dispatch
  exact {
    linked := ⟨(immediates runtime core real lifted folded s t setting site).1,
      (immediates runtime core real lifted folded s t setting site).2, site.lifted.pushed⟩
    litsFit := site.lifted.fits.2
    inRange := fun ins arg at_ member =>
      argInRange_of_registerBelow (registers runtime core real lifted folded s t ins setting site stop stopAt within at_ arg member)
    lits
    types := LiftMixed.types_kept_of_prefix types
    valuesFit := site.lifted.values_fit types }

end LiftHopGeneric

end BeamcProofs.Top
