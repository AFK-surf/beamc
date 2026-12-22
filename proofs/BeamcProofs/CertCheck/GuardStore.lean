import BeamcProofs.CertCheck.ApplyStores
import BeamcProofs.CertCheck.SegprodDispatch

/-!
# A `Store` of a CUT run's walk goes to a `StoreZone` word (K2, CUT-P-GUARD)

`storeZone_of_store`: at a coherent walk state whose current segment step was produced by a `Store`
(`Call`), when the checker accepts the step, the word the machine stores to is a `StoreZone` word:
`WritesOf.stepWritesKeep_of`'s `store`. The segment's address node is the machine's address by E2
(`SegprodSound.addr_writes`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.GuardStore

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.CertCheck.Coh (Coh)
open BeamcProofs.CertCheck.SubstState (Below)

set_option maxHeartbeats 1000000 in
/-- **The word a produced, accepted `Store` writes is a `StoreZone` word.** -/
theorem storeZone_of_store {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {src base : U8} {off : I32}
    (hop : c.op = .Store src base off) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {Zn : BeamcProofs.CertCheck.Region.Zones} {ar ar' : XA} {st st' : certcheck_mach.MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hm : ops[m.pc]? = some (.Store src base off)) (step : BeamcProofs.Sim.MachStep ops m m')
    (pin : PinInv c.pB E m c.sp)
    (pre : c.arA.nodes.val <+: ar.nodes.val) (no : c.arA.overflow = false)
    (hc : Coh Zn (Reads.ofState m) ar st E ρ φ) (ba : Below (ar, st))
    (bm : SegStep.BelowM (ar, st))
    (rb : BeamcProofs.CertCheck.Region.RegionBelow st ar.nodes.val.length)
    (h : certcheck_mach.apply_writes ar st (alloc.vec.Vec.deref ws) = ok (true, ar', st'))
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena ar) (alloc.vec.Vec.deref ws))
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar) (alloc.vec.Vec.deref ws).val →
      BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar) E ρ ∧
        BeamcProofs.CertCheck.TermCmpSubst.CmpAt E.cmpMem (Reads.ofState m) st)
    (fa0 : BeamcProofs.CertCheck.Walk.Facts ar) (fa : BeamcProofs.CertCheck.Walk.Facts ar')
    (opq : BeamcProofs.CertCheck.Extend.OpqFree E)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar')) :
    StoreKeep.StoreZone Zn E (m.addr base.val off) := by
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨wf0, -, -, sm0, -⟩ := fa0
  have eff := (e2_store heq ⟨wf0, sm0, hc.pv⟩ pre no hm step pin).2.1
  obtain ⟨a, ar1, v, ha, hv, -, hws, -, -⟩ := one_op_store heq
  have gv := (reg_writes hv).1
  have grow : ar.nodes.val <+: ar'.nodes.val := (Walk.applyWrites_grows (Reads.ofState m) h).1
  have dv : (alloc.vec.Vec.deref ws).val = ws.val := BeamcProofs.Ssa.deref_val ws
  have hws' := dv.trans hws
  have eff' : StepEffect (wArena ar) E (Reads.ofState m) (Reads.ofState m')
      (alloc.vec.Vec.deref ws).val := by rw [dv]; exact eff
  have hlen : 0 < (alloc.vec.Vec.deref ws).val.length := by rw [hws']; simp
  have hl : ((alloc.vec.Vec.deref ws).val[0]'hlen).loc = .Mem a 8#u8 := by
    rw [List.getElem_of_eq hws' hlen]; rfl
  refine ApplyStores.storeZone_of_segStep (Reads.ofState m) (Reads.ofState m') hc ba bm rb h eff' swf
    cmp fa opq nnv hlen hl fun E' ρ' pv' hsp hctx => ?_
  obtain ⟨wf, -, -, sm, -⟩ := fa
  have pin' : PinInv c.pB E' m c.sp := by
    unfold PinInv at pin ⊢
    rw [hsp, hctx]; exact pin
  exact ((addr_writes ha).2 E' ρ' ar' ⟨wf, sm, pv'⟩ ((gv.1.trans pre).trans grow)
    (ovf_of_grows gv no) m pin').eval pv'

end BeamcProofs.CertCheck.GuardStore
