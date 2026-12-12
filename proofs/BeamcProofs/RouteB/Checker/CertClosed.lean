import BeamcProofs.RouteB.Checker.CertPlacement
import BeamcProofs.RouteB.Checker.CertRows

/-!
# `CERT-OPT`: an unchanged function's steps stay in it (LV, 12-12)

The rows of a `programExt` function target its own interval and call link entries
(`CertRows`); a frame step goes only to its row's targets, its held handlers or a callee entry
(`FrameTargets.frameStep_lands`). This file puts the two together in program coordinates.
-/

namespace BeamcProofs.RouteB.Checker.Placement

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (PcLayout SameFunctionHeader)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programExt programExt_pc_origin
  functionExt_position terminator_before_end programLink InFunc BlockStart CalleeEntry
  instrExt_row termBlockExt_row resumeAt resumeEdge_in_func)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)
open BeamcProofs.Refine.FrameTargets (localTargets callTargets)

/-- **The targets of a source row**, in program coordinates: every row of `programExt` lies in
the interval of a placed function, its static targets stay in that interval, and its local calls
go to link entries of the module. -/
theorem source_row_targets {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt input external = some source) {m p : Nat} {row : FullSsa.Block}
    (read : (source.blocks m)[p]? = some row) :
    ∃ g base, (g, base) ∈ moduleLayout input m ∧ base ≤ p ∧ p < fend (g, base) ∧
      (∀ t ∈ localTargets p row, base ≤ t ∧ t < fend (g, base)) ∧
      ∀ t ∈ callTargets row, CalleeEntry (programLink input) m t := by
  obtain ⟨g, base, old, -, moduleEq, location, oldLink, -, low, cell⟩ :=
    programExt_pc_origin before read
  subst moduleEq
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    functionExt_position old.entryRead old.lowered (offset := p - base) cell
  have ends := terminator_before_end (base := base) rowAt
  have startIn : ∀ t, BlockStart g base t → base ≤ t ∧ t < fend (g, base) := by
    rintro t ⟨b', blk, hb, rfl⟩
    have := terminator_before_end (base := base) hb
    rw [blockPc_add_base] at this ⊢
    unfold fend; dsimp only
    rw [blockPc_add_base]
    omega
  refine ⟨g, base, location, low, ?_, ?_⟩
  · unfold fend; dsimp only
    rcases origin with ⟨i, instrAt, -⟩ | ⟨last, -⟩
    · have := (List.getElem?_eq_some_iff.mp instrAt).1
      omega
    · omega
  rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
  · have inside := (List.getElem?_eq_some_iff.mp instrAt).1
    have resumeIn : ∀ r, resumeAt g base old.entry.params.val b index = some r →
        BlockStart g base r.target := by
      intro r hr
      unfold resumeAt at hr
      split at hr
      · obtain ⟨b', blk, hb, hpc⟩ := resumeEdge_in_func hr
        exact ⟨b', blk, hb, hpc⟩
      · cases hr
    obtain ⟨locals, calls⟩ := instrExt_row (pc := p) resumeIn translated
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases locals t ht with rfl | start
      · unfold fend; dsimp only; omega
      · exact startIn t start
    · rw [← oldLink]; exact calls t ht
  · have pcEq : base + (p - base) = p := by omega
    rw [pcEq] at translated
    obtain ⟨locals, calls⟩ := termBlockExt_row translated
    refine ⟨fun t ht => startIn t (locals t ht), fun t ht => ?_⟩
    rw [← oldLink]; exact calls t ht

end BeamcProofs.RouteB.Checker.Placement
