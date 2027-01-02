import BeamcProofs.CertCheck.CutContract
import BeamcProofs.CertCheck.Tactics
import BeamcProofs.CertCheck.Rebuild
import BeamcProofs.CertCheck.SrcMustFacts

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

/-- `step_code` returns `VALID` only on a `VALID` step code. -/
theorem step_code_valid {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {n0 : Std.Usize} {c : Std.U8}
    (h : certcheck_mach.step_code ar n0 c = ok opt_verify.VALID) : c = opt_verify.VALID := by
  unfold certcheck_mach.step_code at h
  by_cases hc : c = opt_verify.VALID
  · exact hc
  · have hb : (c != opt_verify.VALID) = true := by simpa [bne_iff_ne] using hc
    rw [if_pos hb] at h
    exact absurd (Result.ok_injective h) hc

/-- **One continuing iteration of `path_loop1`** (the path's target walk): a `next_event` call,
then `tgt_event` on its event, then `maybe_advance_smf` on an isolated arena snapshot; the loop stops
running at an end. -/
theorem loop2_cont
    {fi : BeamcCore.Opt.ssa.FuncId} {ma fa : Std.U32} {arity : Std.U16}
    {cc : BeamcCore.Opt.ssa.CallConv}
    {pt rt vts : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {blks : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {seg : opt_verify.seg.Segment}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w : Std.U64} {st : certcheck_mach.MState}
    {code : Std.U8} {ps : certcheck_mach.path_check.P} {smf : certcheck_mach.path_check.SmfCur}
    {cur : certcheck_mach.Cursor}
    {e : Option opt_verify.seg.SegEnd} {running : Bool}
    {x' : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × certcheck_mach.MState × Std.U8 ×
      certcheck_mach.path_check.P × certcheck_mach.path_check.SmfCur ×
      certcheck_mach.Cursor × Option opt_verify.seg.SegEnd × Bool}
    (h : certcheck_mach.path_check.path_loop1.body fi ma fa arity cc pt rt blks vts pc px seg ar w st code ps smf cur e running =
      ok (cont x')) :
    running = true ∧ code = opt_verify.VALID ∧
    ∃ ev ar1 st1 cur1 c2 e2 ar2 st2 ps1 cur2 w1 isb code1 st3 smf1 w2,
      certcheck_mach.next_event ar seg st (alloc.vec.Vec.deref pc.g_arms) cur =
        ok (ev, ar1, st1, cur1) ∧
      certcheck_mach.path_check.is_branch_event ev = ok isb ∧
      certcheck_mach.path_check.tgt_event ar1 seg st1 ps cur1 ev =
        ok ((c2, e2), ar2, st2, ps1, cur2) ∧
      w + 1#u64 = ok w1 ∧
      certcheck_mach.step_code ar2 (alloc.vec.Vec.len ar.nodes) c2 = ok code1 ∧
      certcheck_mach.path_check.maybe_advance_smf code1 isb ar2
        { id := fi, mod_atom := ma, fun_atom := fa, arity := arity, conv := cc,
          param_types := pt, ret_types := rt, blocks := blks, val_types := vts }
        pc px ps1 st2 smf w1 = ok (st3, smf1, w2) ∧
      x' = (ar2, w2, st3, code1, ps1, smf1, cur2, (match e2 with | none => e | some _ => e2),
        e2.isNone) := by
  unfold certcheck_mach.path_check.path_loop1.body at h
  cases running
  · simp at h
  · by_cases hc : code = opt_verify.VALID
    · rw [if_pos rfl, if_pos hc] at h
      refine ⟨rfl, hc, ?_⟩
      peel_bind h as ⟨ev, ar1, st1, cur1⟩ with hne
      peel_bind h as w1 with hw
      peel_bind h as isb with hisb
      peel_bind h as ⟨⟨c2, e2⟩, ar2, st2, ps1, cur2⟩ with hte
      peel_bind h as code1 with hsc
      peel_bind h as ⟨st3, smf1, w2⟩ with hsmf
      refine ⟨ev, ar1, st1, cur1, c2, e2, ar2, st2, ps1, cur2, w1, isb, code1, st3, smf1, w2,
        hne, hisb, hte, hw, hsc, hsmf, ?_⟩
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

set_option maxHeartbeats 1000000 in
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
    | Barrier step op imm args =>
      simp only
      apply avoid_bind; intro i
      apply avoid_bind; intro ss
      apply avoid_bind; intro nres
      apply avoid_bind; intro _
      apply avoid_bind; intro _
      apply avoid_bind; intro _
      apply avoid_bind; intro _
      apply avoid_bind; intro ⟨b, ar2, st1, cur1⟩
      apply avoid_ite
      · apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_ite
        · apply avoid_bind; intro _; apply avoid_bind; intro _; apply avoid_bind; intro _
          apply avoid_bind; intro _
          exact avoid_ok (by simp)
        · apply avoid_bind; intro _; apply avoid_bind; intro _; apply avoid_bind; intro _
          apply avoid_bind; intro _
          exact avoid_ok (by simp)
      · exact avoid_ok (by simp)
    | _ => avoid_tac
  cases ev with
  | End stp e' =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨stp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact absurd rfl (av _ (by intros; simp) _ h)

/-- Fixed path inputs for `maybe_advance_smf` during `path_loop1`. -/
structure SmfCtx where
  f : BeamcCore.Opt.ssa.SsaFunction
  pc : BeamcCore.Opt.opt_verify.cut.PathCert
  px : BeamcCore.Opt.certfmt.PathExt

/-- State of the source-must-facts cursor and work counter across `path_loop1`. -/
abbrev SmfState := certcheck_mach.path_check.SmfCur × Std.U64

/-- One `path_loop1` step's `maybe_advance_smf` transition (after `tgt_event` returned `VALID`). -/
def smfStep (cfg : SmfCtx) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) (st : certcheck_mach.MState) (ev : certcheck_mach.Ev)
    (q : SmfState) (st' : certcheck_mach.MState) (q' : SmfState) : Prop :=
  ∃ isb w1,
    certcheck_mach.path_check.is_branch_event ev = ok isb ∧
    q.2 + 1#u64 = ok w1 ∧
    certcheck_mach.path_check.maybe_advance_smf opt_verify.VALID isb ar
      cfg.f cfg.pc cfg.px ps st q.1 w1 = ok (st', q'.1, q'.2)

theorem smfStep.det {cfg : SmfCtx} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState} {ev : certcheck_mach.Ev}
    {q : SmfState} {st1 st2 : certcheck_mach.MState} {q1 q2 : SmfState}
    (h1 : smfStep cfg ar ps st ev q st1 q1) (h2 : smfStep cfg ar ps st ev q st2 q2) :
    st1 = st2 ∧ q1 = q2 := by
  obtain ⟨b1, w1, hb1, hw1, hs1⟩ := h1
  obtain ⟨b2, w2, hb2, hw2, hs2⟩ := h2
  obtain rfl := Result.ok_injective (hb1.symm.trans hb2)
  obtain rfl := Result.ok_injective (hw1.symm.trans hw2)
  have e := Result.ok_injective (hs1.symm.trans hs2)
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1, Prod.ext e.2.1 e.2.2⟩

theorem smfStep.frame {cfg : SmfCtx} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState} {ev : certcheck_mach.Ev}
    {q : SmfState} {st' : certcheck_mach.MState} {q' : SmfState}
    (h : smfStep cfg ar ps st ev q st' q') :
    BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st st' := by
  obtain ⟨_, _, _, _, hs⟩ := h
  exact BeamcProofs.CertCheck.SrcMustFacts.maybe_advance_smf_frame hs

theorem smfStep.nonbranch {cfg : SmfCtx} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {st : certcheck_mach.MState} {ev : certcheck_mach.Ev}
    {q : SmfState} {st' : certcheck_mach.MState} {q' : SmfState}
    (h : smfStep cfg ar ps st ev q st' q')
    (hn : ∀ a b c, ev ≠ .Branch a b c)
    (hbar : ∀ a b c d, ev ≠ .Barrier a b c d) : st' = st ∧ q'.1 = q.1 := by
  obtain ⟨b, w1, hb, _, hs⟩ := h
  have hbf : b = false := by
    cases ev with
    | Branch a b' c => exact absurd rfl (hn a b' c)
    | Barrier a b' c d => exact absurd rfl (hbar a b' c d)
    | _ => unfold certcheck_mach.path_check.is_branch_event at hb; exact (Result.ok_injective hb).symm
  subst hbf
  unfold certcheck_mach.path_check.maybe_advance_smf at hs
  rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true] at hs
  have e := Result.ok_injective hs
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.1.symm⟩

/-- **The path's target walk** from `(x0, ps0, q0)`: iterations of the walk (`Walk.Iter`, counted),
and at each accepted event without an end, `tgt_event` followed deterministically by `smfStep`
(`maybe_advance_smf` on an isolated arena snapshot). -/
inductive WalkRun (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (cfg : SmfCtx)
    (x0 : BeamcProofs.RouteB.Checker.Walk.WState) (ps0 : certcheck_mach.path_check.P)
    (q0 : SmfState) :
    Nat → BeamcProofs.RouteB.Checker.Walk.WState → certcheck_mach.path_check.P → SmfState → Prop
  | refl : WalkRun s choices cfg x0 ps0 q0 0 x0 ps0 q0
  | iter {n y z ps q} : WalkRun s choices cfg x0 ps0 q0 n y ps q →
      BeamcProofs.RouteB.Checker.Walk.Iter s choices y z →
      WalkRun s choices cfg x0 ps0 q0 (n + 1) z ps q
  | event {n ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2} :
      WalkRun s choices cfg x0 ps0 q0 n (ar, st, cur, ev, false) ps q →
      certcheck_mach.path_check.tgt_event ar s st ps cur ev =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      smfStep cfg ar2 ps1 st2 ev q st3 q2 →
      WalkRun s choices cfg x0 ps0 q0 n
        (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps1 q2

theorem WalkRun.iters {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 n y ps q) {m : Nat}
    {xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState}
    (h0 : xs 0 = y) (hs : ∀ j < m, BeamcProofs.RouteB.Checker.Walk.Iter s choices (xs j) (xs (j + 1))) :
    WalkRun s choices cfg x0 ps0 q0 (n + m) (xs m) ps q := by
  induction m with
  | zero => rw [h0]; exact h
  | succ m ih =>
    exact .iter (ih (fun j hj => hs j (by omega))) (hs m (by omega))

/-- **An accepted path's target walk** (`path_loop1` from `path`'s start, ending `VALID`): a
`WalkRun` from the start to the walk's `End` event. -/
theorem path_loop1_walk
    {fi : BeamcCore.Opt.ssa.FuncId} {ma fa : Std.U32} {arity : Std.U16}
    {cc : BeamcCore.Opt.ssa.CallConv}
    {pt rt vts : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {blks : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {seg : opt_verify.seg.Segment}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w : Std.U64} {st : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {smf : certcheck_mach.path_check.SmfCur}
    {cur : certcheck_mach.Cursor}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w' : Std.U64} {pc' : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st' : certcheck_mach.MState} {ps' : certcheck_mach.path_check.P}
    {cur' : certcheck_mach.Cursor} {tend : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.path_loop1 ar fi ma fa arity cc pt rt blks vts w pc px seg st opt_verify.VALID ps smf cur none true =
      ok (ar', w', pc', st', opt_verify.VALID, ps', cur', tend)) :
    ∃ n stp e q', tend = some e ∧
      WalkRun seg (alloc.vec.Vec.deref pc.g_arms)
        { f := { id := fi, mod_atom := ma, fun_atom := fa, arity := arity, conv := cc,
                 param_types := pt, ret_types := rt, blocks := blks, val_types := vts },
          pc := pc, px := px }
        (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps (smf, w) n
        (ar', st', cur', certcheck_mach.Ev.End stp e, false) ps' q' := by
  let cfg : SmfCtx :=
    { f := { id := fi, mod_atom := ma, fun_atom := fa, arity := arity, conv := cc,
             param_types := pt, ret_types := rt, blocks := blks, val_types := vts },
      pc := pc, px := px }
  let x0 : BeamcProofs.RouteB.Checker.Walk.WState :=
    (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
  let W := WalkRun seg (alloc.vec.Vec.deref pc.g_arms) cfg x0 ps (smf, w)
  unfold certcheck_mach.path_check.path_loop1 at h
  refine loop_success _
    (fun x => x.2.2.2.1 = opt_verify.VALID → ∃ n,
      (x.2.2.2.2.2.2.2.2 = true ∧ x.2.2.2.2.2.2.2.1 = none ∧
        W n (x.1, x.2.2.1, x.2.2.2.2.2.2.1, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
          x.2.2.2.2.1 (x.2.2.2.2.2.1, x.2.1)) ∨
      (x.2.2.2.2.2.2.2.2 = false ∧ ∃ stp e q', x.2.2.2.2.2.2.2.1 = some e ∧
        W n (x.1, x.2.2.1, x.2.2.2.2.2.2.1, certcheck_mach.Ev.End stp e, false)
          x.2.2.2.2.1 q'))
    (fun y => y.2.2.2.2.1 = opt_verify.VALID → ∃ n stp e q', y.2.2.2.2.2.2.2 = some e ∧
      W n (y.1, y.2.2.2.1, y.2.2.2.2.2.2.1, certcheck_mach.Ev.End stp e, false)
        y.2.2.2.2.2.1 q')
    ?_ ?_ _ _ (fun _ => ⟨0, .inl ⟨rfl, rfl, .refl⟩⟩) h rfl
  · rintro ⟨ar1, w1, st1, c1, ps1, smf1, cur1, e1, r1⟩ x' hI hstep
    obtain ⟨hr, hc, ev, ar2, st2, cur2, c2, e2, ar3, st3, ps2, cur3, w2, isb, code1, st4, smf2, w3,
      hne, hisb, hte, hw1, hsc, hsmf, rfl⟩ := loop2_cont hstep
    intro hc2
    simp only at hc2
    rw [hc2] at hsc
    have hc2' := step_code_valid hsc
    subst hr hc hc2'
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
      · exact ⟨n + m, .inl ⟨rfl, rfl, .event hw' hte ⟨isb, w2, hisb, hw1, by rwa [hc2] at hsmf⟩⟩⟩
      · refine ⟨n + m, .inr ⟨rfl, ?_⟩⟩
        obtain ⟨stp, rfl, -, rfl, rfl, rfl, rfl⟩ := tgt_event_some hte
        have hisb_f : isb = false := by
          unfold certcheck_mach.path_check.is_branch_event at hisb
          exact (Result.ok_injective hisb).symm
        subst hisb_f
        unfold certcheck_mach.path_check.maybe_advance_smf at hsmf
        rw [hc2, if_pos rfl, if_neg Bool.false_ne_true] at hsmf
        have hr := Prod.mk.inj (Result.ok_injective hsmf)
        exact ⟨stp, e, (smf1, w1), rfl, by rw [← hr.1]; exact hw'⟩
    · cases hf
  · rintro ⟨ar1, w1, st1, c1, ps1, smf1, cur1, e1, r1⟩ y hI hdone hcy
    unfold certcheck_mach.path_check.path_loop1.body at hdone
    cases r1
    · simp only [Bool.false_eq_true, if_false] at hdone
      ok_inj hdone; subst hdone
      obtain ⟨n, ⟨h1, -⟩ | ⟨-, stp, e, q', he, hw⟩⟩ := hI hcy
      · simp at h1
      · exact ⟨n, stp, e, q', he, hw⟩
    · simp only [if_true] at hdone
      split at hdone
      · peel_bind hdone as ⟨ev, ar2, st2, cur2⟩
        peel_bind hdone
        peel_bind hdone
        peel_bind hdone as ⟨⟨c2, e2⟩, ar3, st3, ps2, cur3⟩
        peel_bind hdone
        peel_bind hdone as ⟨st4, smf2, w3⟩
        rcases e2 with _ | _ <;> simp at hdone
      · ok_inj hdone; subst hdone; exact absurd hcy (by assumption)

/-- With no iteration yet, a running walk state is the start. -/
theorem WalkRun.zero {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 0 y ps q) (h0 : x0.2.2.2.2 = true) :
    y = x0 ∧ ps = ps0 ∧ q = q0 := by
  suffices H : ∀ n y ps q, WalkRun s choices cfg x0 ps0 q0 n y ps q → n = 0 →
      y = x0 ∧ ps = ps0 ∧ q = q0 from H 0 y ps q h rfl
  intro n y ps q h
  induction h with
  | refl => exact fun _ => ⟨rfl, rfl, rfl⟩
  | iter _ _ _ => intro e; omega
  | event hw _ _ ih =>
    intro e
    obtain ⟨hy, -⟩ := ih e
    rw [← hy] at h0
    simp at h0

/-- `finish_barrier`'s write loop only grows the arena (fresh result nodes). -/
theorem finishBarrier_loop2_grow {ws : alloc.vec.Vec opt_verify.seg.Write}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {ok1 : Bool}
    {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => ar.nodes.val <+: x.1.nodes.val ∧ (ar.overflow = true → x.1.overflow = true))
    (fun y => ar.nodes.val <+: y.1.nodes.val ∧ (ar.overflow = true → y.1.overflow = true))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id⟩ h
  · rintro ⟨a, s, k⟩ x' ⟨hp, ho⟩ step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as w
        peel_bind step as ⟨a1, v⟩ with hfresh
        change (Std.bind _ _) = _ at step
        peel_bind step as s1
        peel_bind step as j1
        ok_inj step; subst step
        have g : a.nodes.val <+: a1.nodes.val ∧ (a.overflow = true → a1.overflow = true) := by
          rw [ite_eq_iff] at hfresh
          rcases hfresh with ⟨-, hfresh⟩ | ⟨-, hfresh⟩
          · peel_bind hfresh as ⟨v1, a2⟩ with hf
            change ok _ = _ at hfresh
            ok_inj hfresh
            obtain ⟨rfl, rfl⟩ := hfresh
            exact ⟨(BeamcProofs.CertCheck.Rebuild.fresh_grow hf).1,
              (BeamcProofs.CertCheck.Rebuild.fresh_grow hf).2.1⟩
          · ok_inj hfresh
            obtain ⟨rfl, rfl⟩ := hfresh
            exact ⟨List.prefix_refl _, id⟩
        exact ⟨hp.trans g.1, fun h => g.2 (ho h)⟩
      · simp at step
    · simp at step
  · rintro ⟨a, s, k⟩ y ⟨hp, ho⟩ step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as w
        peel_bind step as ⟨a1, v⟩
        change (Std.bind _ _) = _ at step
        peel_bind step as s1
        peel_bind step as j1
        simp at step
      · ok_inj step; subst step; exact ⟨hp, ho⟩
    · ok_inj step; subst step; exact ⟨hp, ho⟩

/-- A collection boundary (`gc_boundary`, which `apply_gc` and a collecting barrier's
`barrier_gc_step` both run, #1754) only grows the arena: the named premise (BARRIER-GC-GROWS,
owner V2, discharged by `gcBoundary_grow` with the combined GC PR). -/
def BarrierGcGrowsP : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (roots saved : Slice opt_verify.seg.Loc) (entered : Bool)
    o (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (st' : certcheck_mach.MState),
    certcheck_mach.gc_boundary ar st roots saved entered = ok (o, ar', st') →
      ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true)

theorem barrierGcStep_grow (bgc : BarrierGcGrowsP) {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 : certcheck_mach.MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice opt_verify.seg.Write} {o}
    (hg : certcheck_mach.barrier_gc_step ar st kind ws = ok (o, ar1, st1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ (ar.overflow = true → ar1.overflow = true) := by
  unfold certcheck_mach.barrier_gc_step at hg
  cases kind
  case Barrier op a b roots =>
    try simp only at hg
    peel_bind hg as c
    rw [ite_eq_iff] at hg
    rcases hg with ⟨-, hg⟩ | ⟨-, hg⟩
    · peel_bind hg as home
      rw [ite_eq_iff] at hg
      rcases hg with ⟨-, hg⟩ | ⟨-, hg⟩
      · peel_bind hg as saved
        exact bgc _ _ _ _ _ _ _ _ hg
      · ok_inj hg; obtain ⟨-, rfl, -⟩ := hg; exact ⟨List.prefix_refl _, id⟩
    · peel_bind hg as c1
      rw [ite_eq_iff] at hg
      rcases hg with ⟨-, hg⟩ | ⟨-, hg⟩
      · peel_bind hg as c2
        ok_inj hg; obtain ⟨-, rfl, -⟩ := hg; exact ⟨List.prefix_refl _, id⟩
      · ok_inj hg; obtain ⟨-, rfl, -⟩ := hg; exact ⟨List.prefix_refl _, id⟩
  all_goals (try simp only at hg); (ok_inj hg; obtain ⟨-, rfl, -⟩ := hg; exact ⟨List.prefix_refl _, id⟩)

/-- **`finish_barrier` only grows the arena** (its collection through `gc_boundary`, premise
`BarrierGcGrowsP`). -/
theorem finishBarrier_grow (bgc : BarrierGcGrowsP) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {s : opt_verify.seg.Segment} {st st' : certcheck_mach.MState} {step : Std.U32}
    {results terms : Slice Std.U32} {cur cur' : certcheck_mach.Cursor} {b : Bool}
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (b, ar', st', cur')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) := by
  unfold certcheck_mach.finish_barrier at h
  peel_bind h as i
  peel_bind h as stp
  peel_bind h as bw
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as ⟨ws, k, ok1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as ⟨o, ar1, st1⟩ with hg
        have g1 := barrierGcStep_grow bgc hg
        rcases o with _ | c
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, -, -⟩ := e
          exact g1
        · change (Std.bind _ _) = _ at h
          peel_bind h as nc
          peel_bind h as st2a
          peel_bind h as st2
          peel_bind h as cm
          peel_bind h as v
          peel_bind h as ⟨ar2, st3⟩ with hl
          peel_bind h as v1
          ok_inj h
          obtain ⟨-, rfl, -, -⟩ := h
          have g2 := finishBarrier_loop2_grow hl
          exact ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
      · ok_inj h; obtain ⟨-, rfl, -, -⟩ := h; exact ⟨List.prefix_refl _, id⟩
    · ok_inj h; obtain ⟨-, rfl, -, -⟩ := h; exact ⟨List.prefix_refl _, id⟩
  · ok_inj h; obtain ⟨-, rfl, -, -⟩ := h; exact ⟨List.prefix_refl _, id⟩

/-- `tgt_event`'s first loop hands back the record's fields unchanged (only the barrier results
`vals` are looked up). -/
theorem tgt_event_loop0_fields {ps : certcheck_mach.path_check.P} {step : Std.U32}
    {vals : alloc.vec.Vec Std.U32} {j : Std.Usize} {r}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step vals j = ok r) :
    r.1 = ps.env ∧ r.2.1 = ps.readable ∧ r.2.2.2.2.2.2.2.1 = ps.next_pair ∧
      r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.decided := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => r.1 = ps.env ∧ r.2.1 = ps.readable ∧ r.2.2.2.2.2.2.2.1 = ps.next_pair ∧
      r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.decided)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  rintro ⟨v, k⟩ y - step
  unfold certcheck_mach.path_check.tgt_event_loop0.body at step
  dsimp only at step
  rw [ite_eq_iff] at step
  rcases step with ⟨-, step⟩ | ⟨-, step⟩
  · peel_bind step as ⟨i1, v1⟩
    change (Std.bind _ _) = _ at step
    peel_bind step
    peel_bind step
    simp at step
  · ok_inj step; subst step; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem apply_src_projs_keep {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps')) :
    ps'.env = ps.env ∧ ps'.readable = ps.readable ∧ ps'.next_pair = ps.next_pair ∧
      ps'.decided = ps.decided := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨ar1, st1, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`tgt_event` keeps the src environment, readable set and decisions.** -/
theorem tgt_event_keep {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {r}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok r) :
    r.2.2.2.1.env = ps.env ∧ r.2.2.2.1.readable = ps.readable ∧
      r.2.2.2.1.next_pair = ps.next_pair ∧ r.2.2.2.1.decided = ps.decided := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9', v10', vals⟩ with h0
    have k := tgt_event_loop0_fields h0
    simp only at k
    obtain ⟨rfl, rfl, rfl, rfl⟩ := k
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar2, st1, cur1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as st1'
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as l1
        peel_bind h as now
        peel_bind h as v12
        peel_bind h as v13
        ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
      · peel_bind h as now
        peel_bind h as now1
        peel_bind h as v11
        peel_bind h as v12
        ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    · ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩)
  | Gc _ =>
    try simp only at h
    peel_bind h
    peel_bind h
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as i
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v1
    ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | End _ e => simp only at h; ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | Bad x => simp only at h; ok_inj h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The tgt walk keeps the src environment, readable set and decisions** (the src walk starts from them). -/
theorem WalkRun.keep {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : SmfState}
    (h : WalkRun s choices cfg x0 ps0 q0 n y ps q) :
    ps.env = ps0.env ∧ ps.readable = ps0.readable ∧ ps.next_pair = ps0.next_pair ∧ ps.decided = ps0.decided := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | iter _ _ ih => exact ih
  | event _ ht _ ih =>
    have k := tgt_event_keep ht
    simp only at k
    exact ⟨k.1.trans ih.1, k.2.1.trans ih.2.1, k.2.2.1.trans ih.2.2.1, k.2.2.2.trans ih.2.2.2⟩

end BeamcProofs.CertCheck.CutWalk
