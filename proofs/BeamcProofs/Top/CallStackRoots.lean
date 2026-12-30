import BeamcProofs.Top.MachEvInst
import BeamcProofs.CertCheck.SegprodGcInline

/-!
# The StackMap row after a call (CSR-CALLIND-ROW; P3)

`BarCsrSite.ownRoots_barrier` needs the program's StackMap row after the call at `pos` to be the row
of the producer's safepoint (`segprod::call_safepoint`). `CertBridge.MfIn` gives it after a
`CallFunc` / `CallRt` only (the linear certificate has no `CallInd`). At an instance of the selected
program the roots are `machStackRoots` (`InstanceOf.stackRoots`), which reads the safepoint of every
call op, `CallInd` included: so the row holds there for each (`stackRoots_call`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CallStackRoots

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (rootAbs rootRaw)
open BeamcProofs.Top

theorem flocOf_eq (csrs : List Nat) : flocOf csrs = rootAbs csrs := by
  funext r
  unfold flocOf rootAbs rootRaw
  split
  · cases r.loc_kind <;> simp
  · simp

/-- The producer's `call_safepoint` at `pos` is the safepoint of the call returning to `pos + 1`. -/
theorem callSafepoint_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize} {sp : U32}
    (h : mach_verify.segprod.call_safepoint mf pos = ok sp) (hn : sp ≠ opt_verify.seg.NONE) :
    callSafepoint mf (pos.val + 1) = some sp := by
  unfold mach_verify.segprod.call_safepoint at h
  simp only [callSafepoint]
  dsimp only at h
  split at h
  · exact absurd (Result.ok_injective h).symm hn
  · obtain ⟨op, hop, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, he⟩ := vidx_ok _ _ _ hop
    rw [List.getElem?_eq_getElem hlt, ← he]
    cases op <;> simp only at h ⊢ <;>
      first
      | exact absurd (Result.ok_injective h).symm hn
      | exact congrArg some (Result.ok_injective h)

/-- **The StackMap row after a call with a safepoint**, for every call op (`CallFunc`, `CallInd`,
`CallRt`): the row of the safepoint the producer reads. -/
theorem stackRoots_call {csrs : List Nat} {P : Prog} {mp : BeamcCore.Mach.mach.PhysMachProgram}
    (hroots : ∀ g k, P.stackRoots g k = machStackRoots csrs mp g k) {g : Nat}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} (hg : mp.functions.val[g]? = some mf)
    {pos : Usize} {safepoint : U32}
    (hsp : mach_verify.segprod.call_safepoint mf pos = ok safepoint)
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length) :
    P.stackRoots g (pos.val + 1) =
      some ((mf.safepoints.val[safepoint.val]).roots.val.filterMap (rootAbs csrs)) := by
  have hv : safepoint.val ≠ 2 ^ 32 - 1 := by
    intro e; apply hn; apply UScalar.eq_of_val_eq
    rw [BeamcProofs.CertCheck.SegprodSound.seg_none_val, e]; rfl
  rw [hroots]
  unfold machStackRoots
  rw [hg]
  simp only [Option.bind_eq_bind, Option.bind_some, callSafepoint_of hsp hn]
  rw [if_neg hv, List.getElem?_eq_getElem hl, flocOf_eq]
  rfl

end BeamcProofs.Top.CallStackRoots
