import BeamcProofs.RouteB.Checker.GcBifRun
import BeamcProofs.RouteB.Checker.HeapMovesRun
import BeamcProofs.Top.CutProg

/-!
# `MoveStat` and `BifStat` of an accepted program (HEAP-BUMP-8, GC-TGT; V1b)

`HeapMovesRun.MoveStat` is what the heap register's moves ask of a function, `GcBifRun.BifStat` what the step of a term
comparison asks. Here both are read off an accepted `check_program_cut` on x86-64, for the whole program
`CutProg.wprog` of its data:

* `MoveStat.hreg`: `cut_abi`'s heap register is x86-64's (`CutFnStat.cut_abi_x86_heap`);
* `MoveStat.chk`: `check_mach_listed`'s first loop checks every segment in the arena the producer ended in
  (`ListedCuts.checkMach_cutRow`), one segment per cut;
* `BifStat`: `GcBifRun.bifStat_of`, from the accepted `check_mach` at `cut_abi`'s ABI.

Named premises of `moveStat_of`, neither one checked by `check_program_cut` as extracted here:

* `short`: TERMCMP-COUNT-U32 (P1, #2118);
* `logic`: x86-64's logic operations set the flags, a fact of the linked program's constants (at the native instance,
  `CutGuardInst.flagEnv_instX86`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.MoveStatOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.Sim
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls}

/-- **`check_segment` accepts each segment of an accepted function** in the arena the producer ended in. -/
theorem checkSegment_of {target : BeamcCore.Opt.Target} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach' certs sigs g) {ci : Nat} (h : ci < d.segs.val.length) :
    opt_verify.seg.check_segment d.arP d.segs.val[ci] = ok true := by
  obtain ⟨-, hlen, -⟩ := checkMachListed_meta hd.listed
  obtain ⟨_, s, _, -, hs, -, -, hck, -⟩ :=
    (BeamcProofs.CertCheck.ListedCuts.checkMach_cutRow hd.listed).2 ci (by omega)
  rw [List.getElem?_eq_getElem h] at hs
  cases hs
  exact hck

/-- **`MoveStat` of every function of an accepted program** on x86-64, given its two named premises. -/
theorem moveStat_of (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) {rd : RunData} {g : Nat}
    (hg : g < mach'.functions.val.length)
    (short : ∀ pi ci ar0 w0 i y psT lits, Accepted (cutCtxOf E p t g (D g)) pi ci ar0 w0 →
      TgtAt (cutCtxOf E p t g (D g)) pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
        y.2.1.mem.val.length < 4294967296)
    (logic : (E.prog.consts g).logicFlags = true) :
    MoveStat (wprog E p t mach'.functions.val.length D W rd) g where
  hreg := by
    show (D g).abi.heap_reg.val = E.arch.heapReg
    rw [L.arch]
    exact CutFnStat.cut_abi_x86_heap (A.acc g hg).abi
  chk ci hs := by
    show opt_verify.seg.check_segment (W g).arF _ = _
    rw [A.arF g hg]
    exact checkSegment_of (A.acc g hg) hs
  short := short
  logic := logic

/-- **`BifStat` of every function of an accepted program** on x86-64. -/
theorem bifStat_of (A : ProgData low mach' certs sigs E p t D W) {rd : RunData} {g : Nat}
    (hg : g < mach'.functions.val.length) : BifStat (wprog E p t mach'.functions.val.length D W rd) g := by
  have regs : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok (W g).p0.ri := by
    obtain ⟨ri, hri, hregs⟩ := (A.calls g hg).ri
    simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
    subst hri
    exact hregs
  exact GcBifRun.bifStat_of (P := wprog E p t mach'.functions.val.length D W rd) (vals := (D g).vals)
    (A.acc g hg).checked (A.acc g hg).abi (by simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info]) regs

end BeamcProofs.Top.MoveStatOf
