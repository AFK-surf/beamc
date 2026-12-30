import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Top.NarrowHandlerBridge
import BeamcProofs.Top.NarrowHandlerEdgesOk
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Frontend.DecodeShapes

/-!
# Immediate `try_case` after `try` handler labels (`NarrowTryLabelRow`)

Combines `NarrowLiterals.tryLabelCase_of_narrow`, `NarrowLiterals.tryCaseImmediate_of_narrow`,
and `Frontend.check_labels_defs` (from `decode_module`) to prove: for any `try` (`104`) handler
label `lab` in a module accepted by `check_narrow`, the `OP_LABEL` instruction defining `lab` at
position `k` is immediately followed at `k + 1` by `OP_TRY_CASE` (`106`).
-/

namespace BeamcProofs.Top.NarrowTryLabelRow

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa

/-- In a decoded module accepted by `check_narrow`, every `OP_LABEL` defining a label `lab`
pushed by a `try` (`104`) instruction is immediately followed at `k + 1` by `OP_TRY_CASE` (`106`). -/
theorem label_try_case_immediate_of_narrow
    {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    {m : beam.BeamModule} (hm : m ∈ prog.modules.val)
    (decoded : ∃ bytes d, beam.decode_module bytes = ok (.Ok d) ∧ m.code = d.code ∧ m.label_count = d.label_count)
    {lab : U32} (labNZ : lab ≠ 0#u32) (pushed : LiftHandlerOrigin.Pushed m lab false)
    {k : Nat} {labIns : beam.BeamInstr}
    (atK : m.code.val[k]? = some labIns)
    (labOp : labIns.opcode = beam.opcodes.OP_LABEL)
    (labArg : labIns.args.val[0]? = some (.Unsigned (UScalar.cast .U64 lab))) :
    ∃ tc, m.code.val[k + 1]? = some tc ∧ tc.opcode = beam.opcodes.OP_TRY_CASE := by
  obtain ⟨bytes, d, decodedRun, hcode, -⟩ := decoded
  obtain ⟨dv, labelsOk, _⟩ := Frontend.decode_module_operands decodedRun
  obtain ⟨_, labelsUnique⟩ := Frontend.check_labels_defs labelsOk
  obtain ⟨j0, tryIns, a, tryAt, tryOp, tryKind, aAt, labOf⟩ := pushed
  have is104 : tryIns.opcode = beam.opcodes.OP_TRY := by
    rcases tryOp with h | h
    · exact UScalar.eq_of_val_eq (by rw [h]; with_unfolding_all rfl)
    · rw [h] at tryKind; simp at tryKind
  have aEq : a = .Label lab := by
    cases a <;> simp [BeamcCore.Lift.ssa.lift.label_of] at labOf <;>
      first | (subst labOf; exact absurd rfl labNZ) | (subst labOf; rfl)
  have labMem : .Label lab ∈ tryIns.args.val := by
    rw [← aEq]; exact List.mem_of_getElem? aAt
  obtain ⟨k', j, labIns', tc, w, atK', labOp', labArg', wVal, k'ltJ, marks, atJ, tcOp⟩ :=
    NarrowLiterals.tryLabelCase_of_narrow narrow m hm tryIns (List.mem_of_getElem? tryAt)
      is104 lab labMem
  have wEq : w = UScalar.cast .U64 lab := by
    apply UScalar.eq_of_val_eq
    rw [wVal, UScalar.cast_val_eq]
    have hl : lab.val < 2 ^ 32 := by
      have := lab.hBounds; simp [U32.numBits] at this; exact this
    have hmod : lab.val % 2 ^ UScalarTy.U64.numBits = lab.val :=
      Nat.mod_eq_of_lt (Nat.lt_trans hl (by decide))
    exact hmod.symm
  rw [wEq] at labArg'
  have kk' : k' = k := labelsUnique k' k labIns' labIns (UScalar.cast .U64 lab)
    (by rw [← hcode]; exact atK') labOp' (by simp [labArg']) (by rw [← hcode]; exact atK) labOp labArg
  subst k
  obtain ⟨prev, _, atPrev, prevOp⟩ :=
    NarrowLiterals.tryCaseImmediate_of_narrow narrow m hm j tc atJ tcOp
  have jEq : j = k' + 1 := by
    by_contra ne
    have hklt : k' < j - 1 := by omega
    have hltj : j - 1 < j := by omega
    have hjlt : j < m.code.val.length := (List.getElem?_eq_some_iff.mp atJ).1
    have hpm : NarrowLiterals.SourceMarker (m.code.val[j - 1]'(by omega)).opcode :=
      marks (j - 1) (by omega) hklt hltj
    have hprevEq : m.code.val[j - 1]'(by omega) = prev :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans atPrev)
    rw [hprevEq, prevOp] at hpm
    unfold NarrowLiterals.SourceMarker at hpm
    revert hpm
    with_unfolding_all decide
  subst jEq
  exact ⟨tc, atJ, tcOp⟩

end BeamcProofs.Top.NarrowTryLabelRow
