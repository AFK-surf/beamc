import BeamcProofs.CertCheck.Walk

/-!
# TEMPORARY: `CohAtF` with P1's signature (P1 defines it in `Walk.lean` on #1983, 12-19 19:00 UTC)

`CohAt` with the valuation's CSR words, entry SP and `ctx` fixed. This file goes away when P1's
`Walk.CohAtF` lands; the definition is the one P1 sent (14:11 UTC).
-/

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Extend

namespace BeamcProofs.CertCheck.Walk

/-- `CohAt` with the frame's entry words named (P1). -/
def CohAtF (Zn : BeamcProofs.CertCheck.Region.Zones) (R : Reads) (hv : BeamcProofs.Sim.HeapView)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (pin : Nat → Option (BitVec 64)) (lits : certcheck_word.Lits) (entryCsr : Nat → BitVec 64)
    (sp ctx : BitVec 64) (a : Arena × MState) : Prop :=
  Below a ∧ BelowM a ∧ BeamcProofs.CertCheck.Region.RegionBelow a.2 a.1.nodes.val.length ∧
    (∀ p ∈ lits.v.val, p.1.val < a.1.nodes.val.length) ∧
    ∃ E ρ φ, Coh Zn R a.1 a.2 E ρ φ ∧ OpqFree E ∧ BeamcProofs.CertCheck.LiveWalk.Cov E.live a.1 a.2 ∧
      LitsTrue ρ lits ∧ BeamcProofs.CertCheck.LiveWalk.LitsRL E.live a.1 lits ∧ E.view.Le hv ∧
      BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena a.1) E ρ ∧ E.cmpMem = cm ∧
      E.memAt = ma ∧ E.valNode = vn ∧ Pinned pin a.1.nodes.val.length ρ ∧
      E.csr = (fun k => some (entryCsr k)) ∧ E.spEntry = sp ∧ E.ctx = ctx

end BeamcProofs.CertCheck.Walk
