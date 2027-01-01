import BeamcProofs.CertCheck.CsrHomesAt
import BeamcProofs.CertCheck.StartGrows

/-!
# The CSR home table along the target walk (CSR-HOMES-AT wiring; P3)

`CsrHomesAt.HomesTab` at every state of an accepted path's target walk, as LV's `HomesWalk` /
`HomesStart` do for `HomesInv`: the preamble sets the table by `csr_home_nodes` on
`Abi.csr_slots` (`startRun_homes`), the walk keeps it (`walkRun_homes`) and only grows the arena
(`walkRun_grow`), as the preamble after it does (`StartGrows.startGrows`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CsrHomesWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CsrHomesAt (HomesTab homesTab_start)
open BeamcProofs.CertCheck.HomesWalk (walkRun_homes)
open BeamcProofs.CertCheck.HomesStart (startRun_homes)
open BeamcProofs.CertCheck.CutWalk

variable {World : Type}

/-- **`HomesTab` along the target walk**: held at the run's start, it holds at every state the run
passes (running, or a stop the path accepts). -/
theorem homesTab_run (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {cfg : SmfCtx} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {q0 : SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : SmfState} (h : WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    {slots : List (U32 × I64)} (h0 : HomesTab slots (x0.1, x0.2.1)) :
    HomesTab slots (y.1, y.2.1) := by
  have g := walkRun_grow R gcG (barGrows gcG) h hy
  exact h0.keep (walkRun_homes R h hy) ⟨g.1, g.2⟩

/-- **`HomesTab` at every state of an accepted path's target walk** (`TgtAt`), running or at a stop
the path accepts, for the table `Abi.csr_slots`. -/
theorem homesTab_tgtAt (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) :
    HomesTab X.abi.csr_slots.val (y.1, y.2.1) := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  obtain ⟨homes, ar1, hch, hh⟩ := startRun_homes hsr
  have g13 := BeamcProofs.CertCheck.StartGrows.startGrows X ci.val ar0 w0 w1 ar3 st env rd lits hsr homes ar1 hch
  have g34 := paired_results_grow hpr
  obtain ⟨p4s, o4s, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
  have g4s : BeamcProofs.CertCheck.AddSound.Grows ar4 ar4s := ⟨p4s, o4s⟩
  have h1 := homesTab_start hch hh
  rw [BeamcProofs.Ssa.deref_val] at h1
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have hch_eq : stM.csr_homes = st.csr_homes := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  exact homesTab_run R gcG hw hy
    (h1.keep (b := (ar4s, st2s)) (by rw [hst2s, hch_eq])
      (BeamcProofs.CertCheck.AddReach.grows_trans' g13 (BeamcProofs.CertCheck.AddReach.grows_trans' g34 g4s)))

end BeamcProofs.CertCheck.CsrHomesWalk
