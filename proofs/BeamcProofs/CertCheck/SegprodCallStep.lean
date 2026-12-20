import BeamcProofs.CertCheck.SegprodEnter
import BeamcProofs.RouteB.E2.Unentered

/-!
# One call of a segment, machine side (SEGPROD, P4)

A machine state at call `c`'s op (`call_opAt`: the function's ops are `mf`'s and the pc is
`c.pos`) that takes one `MachEv` step moves the producer's offset from `c.sp` to `c.sp'` and keeps
both directions of the `entered` invariant: `EnterInv` (`call_enterInv_step`, from
`enterInv_step` with the producer's half `call_offset`) and `Unent` (`call_unent_step`, from
`unent_step` with `call_offset` / `call_frameEnter_ne`). These are the per-call steps of the
segment-wise induction behind `TgtPc` (`CutInv.TgtPc`'s `EnterInv` / `Unent` conjuncts; #1989, not yet on main).

The remaining premises are the step's own: `cont` (the machine runs on, and lands at op `0` only
at offset `0`: the producer's edge-offset check) and, for `Unent`, that the op does not end the
path (`FrameExit`, `Ret`, `TailJmpInd`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W}
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **The machine is at call `c`'s op**: its function's ops are `mf`'s and its pc is `c.pos`. -/
theorem call_opAt (c : Call mf sigs atoms) {s : BeamcProofs.Sim.MachEv.State W}
    (hf : prog.funcs[s.func]? = some mf.ops.val) (hpc : s.m.pc = c.pos.val) :
    prog.opAt s.func s.m.pc = some c.op := by
  unfold Prog.opAt
  rw [hf, hpc]
  exact c.atOp

/-- **One call keeps `EnterInv`**, moving the offset from `c.sp` to `c.sp'`. -/
theorem call_enterInv_step (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) {s s' : BeamcProofs.Sim.MachEv.State W} {tr}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some c.op)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val s c.sp.val)
    (cont : s'.outcome = .running ∧ (s'.m.pc = 0 → c.sp'.val = 0)) :
    BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val s' c.sp'.val := by
  obtain ⟨frE, frX, other⟩ := call_offset c hr
  refine BeamcProofs.RouteB.E2.enterInv_step h inv (fun f hf => ?_) (fun f hf => ?_)
    (fun hE hX => ?_) cont
  · rw [hop] at hf
    exact frE f (Option.some.inj hf)
  · rw [hop] at hf
    exact frX f (Option.some.inj hf)
  · rw [other (fun f e => hE f (by rw [hop, e])) (fun f e => hX f (by rw [hop, e]))]

/-- **One call keeps `Unent`**, moving the offset from `c.sp` to `c.sp'`, for an op that does not
end the path. -/
theorem call_unent_step (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o) {s s' : BeamcProofs.Sim.MachEv.State W} {tr}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some c.op) {saved : List Nat}
    (inv : BeamcProofs.RouteB.E2.Unent saved s c.sp.val)
    (nX : ∀ f, c.op ≠ .FrameExit f) (nRet : c.op ≠ .Ret) (nT : ∀ r, c.op ≠ .TailJmpInd r) :
    BeamcProofs.RouteB.E2.Unent saved s' c.sp'.val := by
  obtain ⟨-, -, other⟩ := call_offset c hr
  refine BeamcProofs.RouteB.E2.unent_step h inv (fun f hf => ?_) (fun f hf => ?_)
    (fun e => nRet (Option.some.inj (hop.symm.trans e))) (fun r hf => ?_) (fun hE => ?_)
  · rw [hop] at hf
    exact call_frameEnter_ne c hr (Option.some.inj hf)
  · rw [hop] at hf
    exact nX f (Option.some.inj hf)
  · rw [hop] at hf
    exact nT r (Option.some.inj hf)
  · rw [other (fun f e => hE f (by rw [hop, e])) nX]

end BeamcProofs.CertCheck.SegprodTrace
