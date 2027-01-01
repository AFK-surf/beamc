import BeamcProofs.CertCheck.PathGrows
import BeamcProofs.CertCheck.WalkNext

/-!
# The walk's arena holds the producer's (LV)

`Accepted` says its run starts in an arena that grew out of the producer's (`X.arP`; `check_mach` starts from it,
`CheckMachAll.acc_of_checkMach`), and the target walk only grows it. So every node of the producer's calls is the same
node in each arena of the walk. Consumer: `WholeStep.FnStat`, for the premise `pre` of each clause of `StepW`.
-/

namespace BeamcProofs.CertCheck.CutWalk

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck

variable {World : Type} {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}

/-- **No state of an accepted path's target walk is a refused one.** -/
theorem tgtAt_fine (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) :
    BeamcProofs.CertCheck.WalkNext.Fine y := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  cases hw with
  | refl => exact .inl rfl
  | event _ _ _ => exact .inl rfl
  | iter h0 hi =>
    obtain ⟨_, _, z, hz, fz⟩ := BeamcProofs.CertCheck.WalkNext.tgtAt_next hA
      ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, h0⟩ (iter_running hi)
    have e := Result.ok_injective (Eq.trans (Eq.symm hi) hz)
    simp only [ControlFlow.cont.injEq] at e
    exact e ▸ fz

/-- **The producer's nodes are in every arena of an accepted path's target walk.** -/
theorem grow_of_accepted (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) :
    X.arP.nodes.val <+: y.1.nodes.val := by
  have fy := tgtAt_fine hA ht
  obtain ⟨_, _, _, _, hP, -⟩ := hA
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, -, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  obtain ⟨homes, ar1, hch, -⟩ := BeamcProofs.CertCheck.HomesStart.startRun_homes hsr
  have g1 := BeamcProofs.CertCheck.BootRun.csr_home_nodes_grows hch
  have g13 := BeamcProofs.CertCheck.StartGrows.startGrows X ci.val ar0 w0 w1 ar3 st env rd lits hsr homes ar1 hch
  have g34 := paired_results_grow hpr
  obtain ⟨p4s, -, -, -⟩ := apply_src_projs_fields hasp
  have g := walkRun_grow ⟨fun _ => 0, fun _ => 0, none, none, none⟩ gcG (barGrows gcG) hw
    (fy.imp id fun h k e => (h k).resolve_left fun n => n e)
  exact hP.trans (g1.1.trans (g13.1.trans (g34.1.trans (p4s.trans g.1))))

end BeamcProofs.CertCheck.CutWalk
