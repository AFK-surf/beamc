import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftBsMatchPieces

/-!
G4 `bs_match` (opcode 182) sites (workstream D, G4-bsmatch). Draft: statements only.
-/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (Segment eraseRuntimeEvents)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- Front C's per-piece decode bridge (G3b), verbatim; `k = 0` is `PlacementDecodes`. -/
def PlacementPieces : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    ∃ ins pieces, site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧
      LiftGuard.lowerSource site.context s.frame.point.pc ins = some pieces ∧
      ∀ k piece, pieces[k]? = some piece →
        ∃ instruction, folded.fetch { s.frame.point with pc := s.frame.point.pc + k } = some instruction ∧
          SourceImage real { s.frame.point with pc := s.frame.point.pc + k } piece instruction

/-- **Entry into a `bs_match` (for Front C's `.arith` `move` branch).** At a frame placement on a
`bs_match` bytecode, the source's context snapshot `move Context → 2048` is matched by a quiet
target segment (empty unless the context operand is a literal the lifter materialises), after
which the pair is at piece 1 (`MatchPiecePlacement`, `done = 0`), or, for an empty command list,
at the placement of the next bytecode. -/
def MatchPieceStart : Prop :=
  PlacementPieces →
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t s' : State World)
    (events : Trace) (site : LiftMixed.FramePlacement core s.frame t.frame) (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode = 182#u16 →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    events = [] ∧ s'.stack = s.stack ∧ s'.process = s.process ∧
    ∃ count raw t', Segment (LiftSsaExt.step runtime lifted) t count raw t' ∧
      eraseRuntimeEvents raw = [] ∧ t'.stack = t.stack ∧
      { t'.process with reds := 0 } = { t.process with reds := 0 } ∧
      ((∃ piece : LiftMixed.MatchPiecePlacement core s'.frame t'.frame, piece.done = 0) ∨
        LiftMixed.FrameSite core s'.frame t'.frame)

/-- Local stand-in for `StatesAgree` with Front C's 4th case (G0b): the pair agrees, or the source
stands between `bs_match` pieces with the saved stacks and processes agreeing. After G0b this is
`LiftMixed.StatesAgree` and the definition is deleted. -/
def AgreesOrPiece (core : BeamcCore.Opt.ssa.SsaProgram) (program : LiftSsaExt.Program)
    {World : Type} (s t : State World) : Prop :=
  LiftMixed.StatesAgree core program s t ∨
    (Nonempty (LiftMixed.MatchPiecePlacement core s.frame t.frame) ∧
      List.Forall₂ (LiftMixed.SavedFramesAgree core program) s.stack t.stack ∧
      { s.process with reds := 0 } = { t.process with reds := 0 })

/-- **G4-bsmatch.** Every continuing source step from a pair standing between `bs_match` pieces
is simulated by the linked lifted program, ending in agreement: the next piece, the next
bytecode's placement (last command), the fail label (a failed `ensure` / `=:=` test), or the
raising frame (a failed `integer` / `binary` / `skip` without a fail edge). This is the premise of
Front C's `ContinuingSite.piece` (the span-width clause is added verbatim from G0b). -/
def BsMatchSites : Prop :=
  PlacementPieces →
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry linkedEntry : State World),
    Setting runtime core real lifted folded →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    ∀ (s t s' : State World) (events : Trace),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      Reachable (LiftSsaExt.step runtime lifted) linkedEntry t →
      LiftMixed.MatchPiecePlacement core s.frame t.frame →
      List.Forall₂ (LiftMixed.SavedFramesAgree core lifted) s.stack t.stack →
      { s.process with reds := 0 } = { t.process with reds := 0 } →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ raw t', LiftMixed.ObservedSteps core runtime folded lifted s t events raw s' t' ∧
        LiftMixed.LocalSpan folded (LiftSsaExt.step runtime lifted) s s' t raw t' ∧
        AgreesOrPiece core lifted s' t'

end BeamcProofs.Top.LiftHopGeneric
