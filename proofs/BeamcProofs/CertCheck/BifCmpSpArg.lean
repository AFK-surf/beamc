import BeamcProofs.CertCheck.FrameKept
import BeamcProofs.CertCheck.SegprodSound

/-!
# BIFCMP-SP-ARG from the producer's `sp_node` (P1, 12-21)

`FrameKept.SpArg`: the `B_BIFCMP` barrier's 4th argument denotes the machine's stack pointer at the
call. The producer (`segprod` T13) builds it as `sp_node(ar, s)`, `s` its stack-pointer offset, and
its invariant `PinInv` says the machine's `sp` is `spEntry + s`. Any arena that extends the
producer's reads that node as `E.spEntry + s` (`SegprodSound.sp_node_at`), and `base_off` reads the
same word as `E.spEntry + sk` (`base_off_sound`), so `sk = s` as words; `Frame` makes `E.spEntry`
the run's entry SP.

* `spArg_of_sp_node`: `SpArg (Frame entryCsr sp ctx)`, for a step whose 4th argument is `sp_node`'s.
-/

namespace BeamcProofs.CertCheck.BifCmpSpArg

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.FrameKept

variable {Zn : BeamcProofs.CertCheck.Region.Zones}

/-- **BIFCMP-SP-ARG from the producer**: the 4th argument is `sp_node ar0 d`'s node (`hn`, `h3`), the
walk's arena `A` extends the producer's (`g`, `wf`), and the machine's stack pointer before the call
is the entry SP plus `d` (`hsp`, the producer's `PinInv`). -/
theorem spArg_of_sp_node {entryCsr : Nat → BitVec 64} {sp ctx : BitVec 64} {R R' : Reads}
    {spR : Nat} {ar0 ar1 A : Arena} {S : MState} {args : Slice U32} {d : I64} {v : U32}
    (hn : mach_verify.segprod.sp_node ar0 d = ok (v, ar1))
    (g : BeamcProofs.CertCheck.AddSound.Grows ar1 A)
    (wf : BeamcProofs.CertCheck.SegprodSound.WFC A)
    (h3 : args.val[3]? = some v) (hsp : R.reg spR = sp + d.bv) :
    SpArg (Frame entryCsr sp ctx) Zn R R' spR A S args := by
  intro E ρ φ hc hP i1 sb sk hi hb hs
  have ei : i1 = v := by rw [h3] at hi; exact (Option.some.inj hi).symm
  subst ei
  have no1 : ar1.overflow = false := by
    cases e : ar1.overflow
    · rfl
    · have := g.2 e; rw [hc.noOvf] at this; cases this
  have hv : ρ i1.val = E.spEntry + d.bv :=
    (((BeamcProofs.CertCheck.SegprodSound.sp_node_at hn).2 A wf g.1 no1).2) E ρ hc.pv hc.small
  have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
  have ea : ρ i1.val = ρ sb.val + sk.bv := BeamcProofs.CertCheck.MemReadSem.base_off_sound val hb
  have eb : E.spEntry = ρ sb.val := BeamcProofs.CertCheck.Region.baseWord_eq hc.pv hs
  rw [hsp, ← hP.2.1, ← hv, ea, eb]

end BeamcProofs.CertCheck.BifCmpSpArg
