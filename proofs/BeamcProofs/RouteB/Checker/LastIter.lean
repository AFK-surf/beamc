import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.WalkStateAt

/-!
# The walk's last iteration (CUT-P-ENDS; LV)

At a path's last step the target walk raises its `End`: `last_iter` gives the iteration the end arms (`ret_vals`,
`edge_cut`, …) ask for, from an accepted run alone, and what `CutEndLabel.walk_end` says of the end.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.LastIter

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutEndLabel (walk_end)
open BeamcProofs.CertCheck.Walk (Facts ValUniq)
open BeamcProofs.RouteB.Checker.EmptyWire (facts_at)
open BeamcProofs.RouteB.Checker.Walk (WState Iter iter_running)
open BeamcProofs.RouteB.Checker.WalkStateAt (walk_length)

variable {World : Type}

/-- **At the last step of an accepted run the walk raises its `End`**, from that step's segment end. -/
theorem last_iter {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) {i : Nat}
    (hi : i + 1 = tr.length) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) (y : WState)
      (psT : certcheck_mach.path_check.P) (lits : certcheck_word.Lits) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
      (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (stp : U32) (e : opt_verify.seg.SegEnd),
      TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ Facts y.1 ∧ ValUniq y.1 ∧
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .End stp e, false) ∧
      cur = y.2.2.1 ∧ tr[i]? = some (cur.step.val, 0) ∧
      BeamcProofs.CertCheck.CutEndLabel.EndFacts X.segs.val[ci.val] tr cur e := by
  obtain ⟨a, w, h, -⟩ := id hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, stM, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    sp, ar4s, st2s, ps0, tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al,
    hsr, hal, hsm, hsp, hasp, ⟨smf0, hsmf0, hloop⟩, -, -, -, hbf, hpr, htr, -, -⟩ :=
    path_valid_start h
  obtain ⟨_, _, r⟩ := id ht
  obtain ⟨n, stp, e, qE, -, hw⟩ := path_loop1_walk hloop
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  have hlen := walk_length hw rfl c0
  have hef := walk_end hw rfl c0
  obtain ⟨m, y, hm, hw', hit⟩ := WalkRun.stopped_inv rfl hw rfl
  obtain rfl : m = i := by omega
  have hT : TgtAt X pi ci ar0 w0 m y ps lits :=
    ⟨hpc, hpx, hseg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, qE,
      hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw'⟩
  have hy := Walk.iter_running hit
  obtain ⟨fa, vu⟩ := facts_at hA ht (by omega) hT hy
  refine ⟨hpc, hseg, y, ps, lits, ar5, st3, cur, stp, e, hT, hy, fa, vu, hit, ?_, ?_, hef⟩
  · obtain ⟨ay, sy, cy, ey, ry⟩ := y
    simp only at hy
    subst hy
    exact (BeamcProofs.CertCheck.CutEndLabel.body_end hit rfl).2.1
  · rw [← hef.1, List.getLast?_eq_getElem?]
    congr 1
    omega

end BeamcProofs.RouteB.Checker.LastIter
