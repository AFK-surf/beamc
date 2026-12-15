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

/-- `x` never succeeds with a value satisfying `bad`. -/
def Avoid {β : Type} (bad : β → Prop) (x : Result β) : Prop := ∀ y, x = ok y → ¬ bad y

theorem avoid_ok {β : Type} {bad : β → Prop} {y : β} (h : ¬ bad y) : Avoid bad (ok y) := by
  intro y' e; rw [← Result.ok_injective e]; exact h

theorem avoid_bind {γ β : Type} {bad : β → Prop} {m : Result γ} {k : γ → Result β}
    (h : ∀ a, Avoid bad (k a)) : Avoid bad (Std.bind m k) := by
  intro y e
  obtain ⟨a, _, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
  exact h a y e

theorem avoid_ite {β : Type} {bad : β → Prop} {c : Prop} [Decidable c] {a b : Result β}
    (ha : Avoid bad a) (hb : Avoid bad b) : Avoid bad (ite c a b) := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha
  · rw [if_neg hc]; exact hb

theorem avoid_ite_true {β : Type} {bad : β → Prop} {c : Prop} [Decidable c] {a b : Result β}
    (hc : c) (ha : Avoid bad a) : Avoid bad (ite c a b) := by
  rw [if_pos hc]; exact ha

/-- Goal-directed: an extracted body built from `ok`, binds, `if`s and `match`es avoids `bad`
when every `ok` leaf does. -/
macro "avoid_tac" : tactic =>
  `(tactic| repeat' (first
      | ((with_reducible apply avoid_bind);
          first
            | (intro ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; try cases a)
            | (intro ⟨a, _, _⟩; try cases a)
            | (intro ⟨a, _⟩; try cases a)
            | intro _)
      | (with_reducible apply avoid_ite)
      | ((with_reducible apply avoid_ok); simp)
      | split
      | (change Avoid _ (ite _ _ _))
      | (change Avoid _ (Std.bind _ _))
      | (change Avoid _ (ok _))
      | (dsimp only)))

set_option maxHeartbeats 3000000 in
/-- The walk's running iteration always continues. -/
theorem walk_body_running {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} :
    Avoid (fun y => ∃ r, y = done r)
      (certcheck_mach.next_event_loop.body s choices ar st cur ev true) := by
  unfold certcheck_mach.next_event_loop.body
  refine avoid_ite_true rfl ?_
  avoid_tac

/-- The walk's iteration is done only when not running, and returns its state. -/
theorem walk_body_done {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {run : Bool}
    {r : certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
      certcheck_mach.Cursor}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev run = ok (done r)) :
    run = false ∧ r = (ev, ar, st, cur) := by
  cases run
  · unfold certcheck_mach.next_event_loop.body at h
    simp only [Bool.false_eq_true, if_false, Result.ok.injEq, ControlFlow.done.injEq] at h
    exact ⟨rfl, h.symm⟩
  · exact absurd ⟨r, rfl⟩ (walk_body_running _ h)

/-- `tgt_event` ends the walk only at an `End` event, which it leaves unchanged. -/
theorem tgt_event_some {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {c : Std.U8} {e : opt_verify.seg.SegEnd}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState}
    {ps1 : certcheck_mach.path_check.P} {cur2 : certcheck_mach.Cursor}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((c, some e), ar2, st2, ps1, cur2)) :
    ∃ stp, ev = .End stp e ∧ c = opt_verify.VALID ∧ ar2 = ar ∧ st2 = st ∧ ps1 = ps ∧
      cur2 = cur := by
  have av : ∀ ev', (∀ stp e', ev' ≠ .End stp e') →
      Avoid (fun y : (Std.U8 × Option opt_verify.seg.SegEnd) × BeamcCore.Opt.ssa_sym.sym.Arena ×
          certcheck_mach.MState × certcheck_mach.path_check.P × certcheck_mach.Cursor =>
        y.1.2.isSome) (certcheck_mach.path_check.tgt_event ar seg st ps cur ev') := by
    intro ev' hne
    unfold certcheck_mach.path_check.tgt_event
    cases ev' with
    | End stp e' => exact absurd rfl (hne stp e')
    | _ => avoid_tac
  cases ev with
  | End stp e' =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨stp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact absurd rfl (av _ (by intros; simp) _ h)

/-- **The path's target walk** from `(x0, ps0)`: iterations of the walk (`Walk.Iter`, counted) and,
at each event the walk returns, `tgt_event` with `VALID` and no end (the walk restarts). -/
inductive WalkRun (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (x0 : BeamcProofs.RouteB.Checker.Walk.WState) (ps0 : certcheck_mach.path_check.P) :
    Nat → BeamcProofs.RouteB.Checker.Walk.WState → certcheck_mach.path_check.P → Prop
  | refl : WalkRun s choices x0 ps0 0 x0 ps0
  | iter {n y z ps} : WalkRun s choices x0 ps0 n y ps →
      BeamcProofs.RouteB.Checker.Walk.Iter s choices y z → WalkRun s choices x0 ps0 (n + 1) z ps
  | event {n ar st cur ev ps ar2 st2 ps1 cur2} :
      WalkRun s choices x0 ps0 n (ar, st, cur, ev, false) ps →
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      WalkRun s choices x0 ps0 n (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps1

theorem WalkRun.iters {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) {m : Nat} {xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState}
    (h0 : xs 0 = y) (hs : ∀ j < m, BeamcProofs.RouteB.Checker.Walk.Iter s choices (xs j) (xs (j + 1))) :
    WalkRun s choices x0 ps0 (n + m) (xs m) ps := by
  induction m with
  | zero => rw [h0]; exact h
  | succ m ih =>
    exact .iter (ih (fun j hj => hs j (by omega))) (hs m (by omega))

/-- **An accepted path's target walk** (`path_loop2` from `path`'s start, ending `VALID`): a
`WalkRun` from the start to the walk's `End` event. -/
theorem path_loop2_walk {pc : opt_verify.cut.PathCert} {seg : opt_verify.seg.Segment}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w : Std.U64} {st : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w' : Std.U64} {pc' : opt_verify.cut.PathCert}
    {st' : certcheck_mach.MState} {ps' : certcheck_mach.path_check.P}
    {cur' : certcheck_mach.Cursor} {tend : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.path_loop2 ar w pc seg st opt_verify.VALID ps cur none true =
      ok (ar', w', pc', st', opt_verify.VALID, ps', cur', tend)) :
    ∃ n stp e, tend = some e ∧
      WalkRun seg (alloc.vec.Vec.deref pc.g_arms)
        (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps n
        (ar', st', cur', certcheck_mach.Ev.End stp e, false) ps' := by
  let x0 : BeamcProofs.RouteB.Checker.Walk.WState :=
    (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
  let W := WalkRun seg (alloc.vec.Vec.deref pc.g_arms) x0 ps
  unfold certcheck_mach.path_check.path_loop2 at h
  refine loop_success _
    (fun x => x.2.2.2.1 = opt_verify.VALID → ∃ n,
      (x.2.2.2.2.2.2.2 = true ∧ x.2.2.2.2.2.2.1 = none ∧
        W n (x.1, x.2.2.1, x.2.2.2.2.2.1, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
          x.2.2.2.2.1) ∨
      (x.2.2.2.2.2.2.2 = false ∧ ∃ stp e, x.2.2.2.2.2.2.1 = some e ∧
        W n (x.1, x.2.2.1, x.2.2.2.2.2.1, certcheck_mach.Ev.End stp e, false) x.2.2.2.2.1))
    (fun y => y.2.2.2.2.1 = opt_verify.VALID → ∃ n stp e, y.2.2.2.2.2.2.2 = some e ∧
      W n (y.1, y.2.2.2.1, y.2.2.2.2.2.2.1, certcheck_mach.Ev.End stp e, false) y.2.2.2.2.2.1)
    ?_ ?_ _ _ (fun _ => ⟨0, .inl ⟨rfl, rfl, .refl⟩⟩) h rfl
  · rintro ⟨ar1, w1, st1, c1, ps1, cur1, e1, r1⟩ x' hI hstep
    obtain ⟨hr, hc, ev, ar2, st2, cur2, c2, e2, ar3, st3, ps2, cur3, w2, hne, hte, -, rfl⟩ :=
      loop2_cont hstep
    intro hc2
    subst hr hc hc2
    obtain ⟨n, ⟨-, he1, hw⟩ | ⟨hf, -⟩⟩ := hI rfl
    · obtain ⟨m, xs, h0, hs, hlast⟩ := next_event_trace hne
      obtain ⟨hrun, hres⟩ := walk_body_done hlast
      have hw' := hw.iters h0 hs
      have hxs : xs m = (ar2, st2, cur2, ev, false) := by
        rcases hm : xs m with ⟨a, b, c, d, f⟩
        rw [hm] at hres hrun
        simp only [Prod.mk.injEq] at hres hrun ⊢
        exact ⟨hres.2.1.symm, hres.2.2.1.symm, hres.2.2.2.symm, hres.1.symm, hrun⟩
      rw [hxs] at hw'
      subst he1
      rcases e2 with _ | e
      · exact ⟨n + m, .inl ⟨rfl, rfl, .event hw' hte⟩⟩
      · refine ⟨n + m, .inr ⟨rfl, ?_⟩⟩
        obtain ⟨stp, rfl, -, rfl, rfl, rfl, rfl⟩ := tgt_event_some hte
        exact ⟨stp, e, rfl, hw'⟩
    · cases hf
  · rintro ⟨ar1, w1, st1, c1, ps1, cur1, e1, r1⟩ y hI hdone hcy
    unfold certcheck_mach.path_check.path_loop2.body at hdone
    cases r1
    · simp only [Bool.false_eq_true, if_false] at hdone
      ok_inj hdone; subst hdone
      obtain ⟨n, ⟨h1, -⟩ | ⟨-, stp, e, he, hw⟩⟩ := hI hcy
      · simp at h1
      · exact ⟨n, stp, e, he, hw⟩
    · simp only [if_true] at hdone
      split at hdone
      · peel_bind hdone as ⟨ev, ar2, st2, cur2⟩
        peel_bind hdone
        peel_bind hdone as ⟨⟨c2, e2⟩, ar3, st3, ps2, cur3⟩
        rcases e2 with _ | _ <;> simp at hdone
      · ok_inj hdone; subst hdone; exact absurd hcy (by assumption)

end BeamcProofs.CertCheck.CutWalk
