/-
**The `jump` family on F0 programs (Front C).** Under the allowlist the only source jumps are the
lowerings of `label` (1), `int_code_end` (3) and `line` (153), each `jump (pc + 1)` (`lowered_label`).
A reachable agreeing pair is a placement or a pending block label (`F0PlacedOrLabel`); the pending
label is `ContinuingSite.blockLabel`, and a placement decodes (`PlacementDecodes`) to one of the
three inert opcodes, whose sites are `JumpPlacedF0`.
-/
import BeamcProofs.Top.LiftHopF0Lowered

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- The image of a reference jump is the jump itself (no record, name or closure-tail rewrite
touches it). -/
theorem sourceImage_jump {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core} {point : Point}
    {pc : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.jump pc)) instruction) :
    instruction = .reference (.jump pc) := by
  simpa [SourceImage, LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.resolveRecords] using image

/-- **The placed sites of the three inert F0 opcodes (Front C).** At a placement whose bytecode
is `label`, `int_code_end` or `line`, fetching `jump (pc + 1)`, the pair is a continuing site. -/
def JumpPlacedF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded → F0Only real → F0CodeFits real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val ∈ [1, 3, 153] →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
    LiftMixed.StatesAgree core lifted s t →
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

end BeamcProofs.Top.LiftHopGeneric
