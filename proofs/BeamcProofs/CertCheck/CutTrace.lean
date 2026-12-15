import BeamcProofs.CertCheck.CutContract
import BeamcProofs.CertCheck.Tactics

/-! # Traces of the checker's loops (LV, CUT-SWITCH walk glue)

`loop_trace`: a successful `loop` is a finite sequence of continuing iterations ending in one that
is done. Indexed form (`seq_of_rtg`): states `xs 0 … xs n` with `xs 0` the start. Applied to the
target walk (`next_event`): the iterations V2's `walk_coh` runs over (`Walk.Iter`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.Opt.Escape (loop_success)

/-- A continuing iteration of `body`. -/
def ContStep {α β : Type} (body : α → Result (ControlFlow α β)) (a b : α) : Prop :=
  body a = ok (cont b)

/-- **A successful loop is a trace**: continuing iterations, then one that is done. -/
theorem loop_trace {α β : Type} (body : α → Result (ControlFlow α β)) (x0 : α) (y : β)
    (h : loop body x0 = ok y) :
    ∃ xn, Relation.ReflTransGen (ContStep body) x0 xn ∧ body xn = ok (done y) :=
  loop_success body (fun x => Relation.ReflTransGen (ContStep body) x0 x)
    (fun y => ∃ xn, Relation.ReflTransGen (ContStep body) x0 xn ∧ body xn = ok (done y))
    (fun _ _ hx hb => hx.tail hb) (fun x _ hx hb => ⟨x, hx, hb⟩) x0 y .refl h

/-- A reflexive-transitive chain as an indexed sequence. -/
theorem seq_of_rtg {α : Type} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (n : Nat) (xs : Nat → α), xs 0 = a ∧ xs n = b ∧ ∀ j < n, r (xs j) (xs (j + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | @tail b' c _ hbc ih =>
    obtain ⟨n, xs, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun j => if j ≤ n then xs j else c, by simp [h0], by simp, fun j hj => ?_⟩
    by_cases hj' : j + 1 ≤ n
    · simp only [show j ≤ n by omega, hj', if_true]
      exact hs j (by omega)
    · have hjn : j = n := by omega
      subst hjn
      simp only [le_refl, if_true, show ¬ (j + 1 ≤ j) by omega, if_false]
      rw [hn]
      exact hbc

/-- **The target walk of one `next_event` call** is a sequence of `Walk.Iter`s from the call's
start (event `Bad CM_SEGMENT`, running) to a state whose iteration returns the event. -/
theorem next_event_trace {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {choices : Slice Std.U32} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st' : certcheck_mach.MState} {cur' : certcheck_mach.Cursor}
    (h : certcheck_mach.next_event ar s st choices cur = ok (ev, ar', st', cur')) :
    ∃ (n : Nat) (xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState),
      xs 0 = (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ∧
      (∀ j < n, BeamcProofs.RouteB.Checker.Walk.Iter s choices (xs j) (xs (j + 1))) ∧
      certcheck_mach.next_event_loop.body s choices (xs n).1 (xs n).2.1 (xs n).2.2.1
        (xs n).2.2.2.1 (xs n).2.2.2.2 = ok (done (ev, ar', st', cur')) := by
  unfold certcheck_mach.next_event certcheck_mach.next_event_loop at h
  obtain ⟨xn, chain, last⟩ := loop_trace _ _ _ h
  obtain ⟨n, xs, h0, hn, hs⟩ := seq_of_rtg chain
  refine ⟨n, xs, h0, fun j hj => ?_, ?_⟩
  · have := hs j hj
    unfold ContStep at this
    exact this
  · rw [hn]
    exact last

/-- **One continuing iteration of `path_loop2`** (the path's target walk): a `next_event` call,
then `tgt_event` on its event; the loop stops running at an end. -/
theorem loop2_cont {pc : opt_verify.cut.PathCert} {seg : opt_verify.seg.Segment}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w : Std.U64} {st : certcheck_mach.MState}
    {code : Std.U8} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {e : Option opt_verify.seg.SegEnd} {running : Bool}
    {x' : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × certcheck_mach.MState × Std.U8 ×
      certcheck_mach.path_check.P × certcheck_mach.Cursor × Option opt_verify.seg.SegEnd × Bool}
    (h : certcheck_mach.path_check.path_loop2.body pc seg ar w st code ps cur e running =
      ok (cont x')) :
    running = true ∧ code = opt_verify.VALID ∧
    ∃ ev ar1 st1 cur1 c2 e2 ar2 st2 ps1 cur2 w1,
      certcheck_mach.next_event ar seg st (alloc.vec.Vec.deref pc.g_arms) cur =
        ok (ev, ar1, st1, cur1) ∧
      certcheck_mach.path_check.tgt_event ar1 seg st1 ps cur1 ev =
        ok ((c2, e2), ar2, st2, ps1, cur2) ∧
      w + 1#u64 = ok w1 ∧
      x' = (ar2, w1, st2, c2, ps1, cur2, (match e2 with | none => e | some _ => e2),
        e2.isNone) := by
  unfold certcheck_mach.path_check.path_loop2.body at h
  cases running
  · simp at h
  · by_cases hc : code = opt_verify.VALID
    · rw [if_pos rfl, if_pos hc] at h
      refine ⟨rfl, hc, ?_⟩
      peel_bind h as ⟨ev, ar1, st1, cur1⟩ with hne
      peel_bind h as w1 with hw
      peel_bind h as ⟨⟨c2, e2⟩, ar2, st2, ps1, cur2⟩ with hte
      refine ⟨ev, ar1, st1, cur1, c2, e2, ar2, st2, ps1, cur2, w1, hne, hte, hw, ?_⟩
      rcases e2 with _ | _ <;>
        (simp at h; first | (subst h; rfl) | exact h.symm | exact h)
    · rw [if_pos rfl, if_neg hc] at h
      simp at h

end BeamcProofs.CertCheck.CutWalk
