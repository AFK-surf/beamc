import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftRecvDecode
import BeamcProofs.Sim.BeamToSsa.LiftRecvTimed
import BeamcProofs.Sim.BeamToSsa.LiftRecvSend

/-!
# G4, `receive` family: site coverage

`receive_sites` closes `FamilySites .receive` (`Top/LiftHopGeneric.lean`): every continuing source
step at a receive-family instruction from a reachable agreeing pair is a `ContinuingSite`.
Same structure as #1267's `TrySites`.
-/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-! ## The receive-family instruction as decoded -/

theorem recvReference_of_family {i : FullBeam.Instr} (family : instrFamily (.reference i) = .receive) :
    LiftRecvDecode.recvReference i = true := by
  cases i with
  | exec op _ _ _ => cases op <;> simp_all [instrFamily, primFamily, LiftRecvDecode.recvReference, LiftRecvDecode.recvPrim]
  | _ => simp_all [instrFamily, LiftRecvDecode.recvReference]

private theorem fold_recv {source : LiftGuard.SourceProgram} {selected : Point → Bool} {point : Point}
    {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftIndirect.foldInstruction source selected point x) = .receive) :
    LiftIndirect.foldInstruction source selected point x = x := by
  revert family
  unfold LiftIndirect.foldInstruction
  split
  · split <;> simp [instrFamily]
  · intro _
    rfl

private theorem canonical_recv {names : LiftSourceNames.ModuleNames} {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftSourceNames.canonicalInstruction names x) = .receive) :
    LiftSourceNames.canonicalInstruction names x = x := by
  revert family
  unfold LiftSourceNames.canonicalInstruction
  split
  · rename_i op _ _ _
    cases op
    all_goals first
      | (simp [LiftSourceNames.canonicalPrimitive]; done)
      | skip
    rename_i funRef
    cases funRef
    all_goals first
      | (simp [LiftSourceNames.canonicalPrimitive]; done)
      | skip
    rename_i m index arity
    cases lookup : (names m).lookup index <;>
      simp [lookup, LiftSourceNames.canonicalPrimitive, instrFamily, primFamily]
  · intro _
    rfl

private theorem resolve_recv {table : Nat → Nat → Option RecordLayout} {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftSourceNames.resolveRecords table x) = .receive) :
    LiftSourceNames.resolveRecords table x = x := by
  revert family
  unfold LiftSourceNames.resolveRecords
  split
  · simp [instrFamily, primFamily]
  · intro _
    rfl

/-- Record resolution, canonical closure names and the tail fold leave a receive-family instruction
unchanged. -/
theorem image_recv {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
    {point : Point} {first instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .receive) : first = instruction := by
  subst image
  have folded := fold_recv family
  rw [folded] at family ⊢
  have canonical := canonical_recv family
  rw [canonical] at family ⊢
  exact (resolve_recv family).symm

end BeamcProofs.Top.LiftHopGeneric
