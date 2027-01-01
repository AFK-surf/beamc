import BeamcProofs.RouteB.Checker.EmptyArr
import BeamcProofs.RouteB.Checker.EmptySel
import BeamcProofs.RouteB.Checker.NoTrapRun
import BeamcProofs.RouteB.Checker.StubBounds

/-!
# The walk's place after a macro step (EMPTY-STEPS; LV)

`EmptyPos` at the boundary `k'` a macro step comes to, `(k', 0)` (`emptyPos_macro`). The walk's next step is another
call's first, or a later one of the same call (`EmptyInner.next_step`), and then

* it is not one after a call's empty first step: the machine comes from `k` to that call before the next boundary
  (`leads_call`), so its empty step is counted in `EmptySteps.E k` and taken (`lead_gone`);
* a `Jcc`'s `End Edge` is met with the machine at the cut the edge leads to: after the taken branch (`edge_branch`) or
  back from the cold stub (`edge_stub`).

At `(k', 0)` a path that goes on is at no cut point (`notCut_macro`, `notCut_ret`): the step it made to one leaves its
`End Edge` as an empty step there (`EmptySteps.arr`).

After a call with its return the step left is a `Barrier`, whose call pushed no other step (`emptyPos_barrier`).

Named premises: `stubB` and `back` (T6: no boundary at a cut is inside a cold stub; a stub's own run is back at its
label), `arm` (the arm of the path is the machine's, `OnArm`).
-/

namespace BeamcProofs.RouteB.Checker.EmptyArrive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.JccSteps (call_shape kinds)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.EmptyInner
open BeamcProofs.RouteB.Checker.EmptyMoved
open BeamcProofs.RouteB.Checker.EmptySel
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EventTgt (kind_at rt_answer)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {World : Type}

/-! ## The steps of a call -/

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {c : Call W.mf W.sigs W.atoms}
  (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
include I

omit I in
/-- A `Jcc`'s call hands back no step. -/
theorem jcc_noStep {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l) :
    ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
  rcases call_shape c hop with ⟨-, h, -⟩ | ⟨h, -⟩
  · exact h
  · intro k ws e
    rw [h] at e
    cases e

/-- A `Jcc`'s call pushes no `Barrier`. -/
theorem jcc_notBarrier {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l) {n : Nat} {a : SymStep}
    (ha : steps[n]? = some a) (hc : W.C ci n = some c) : ∀ x r1 r2 v, a.kind ≠ .Barrier x r1 r2 v := by
  intro x r1 r2 v hk
  obtain ⟨lo, b, hb, same⟩ := pushed_step I (jcc_noStep hop) ha hc
  have hbk : b.kind = .Barrier x r1 r2 v := by
    have h1 := same.1.symm
    rw [hk] at h1
    exact kind_of_skel h1 fun _ _ _ e => by cases e
  have no : ∀ {L : List opt_verify.seg.StepKind}, kinds c.pA = kinds c.pB ++ L →
      (∀ k ∈ L, ∀ x r1 r2 v, k ≠ .Barrier x r1 r2 v) → False := fun k1 h => by
    obtain ⟨m, -, hm⟩ := kind_at lo hb k1
    exact h _ (List.mem_of_getElem? hm) _ _ _ _ hbk
  obtain ⟨o, hst⟩ := jcc_stub c hop (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
  rcases call_shape c hop with ⟨-, -, h3, h4⟩ |
    ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, _, _, _, hks⟩ | ⟨_, -, -, _, _, _, _, rfl⟩⟩
  · cases o with
    | some sb =>
      obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := h3 ⟨sb, hst⟩ <;> exact no k1 (by simp)
    | none =>
      obtain ⟨ks, k1, rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩⟩ := h4 hst
      · exact no k1 (by simp)
      · exact no k1 (by simp)
      · exact no k1 (by simp)
  · rcases hks with rfl | rfl <;> exact no k1 (by simp)
  · exact no k1 (by simp)

/-- **A call with an empty step first pushes no `Barrier` first.** -/
theorem lead_notBarrier (ne : NoErr (W.C ci)) (h : LeadCall c) {n : Nat} {a : SymStep} (ha : steps[n]? = some a)
    (hc : W.C ci n = some c) (hn : n = c.pB.steps.val.length) : ∀ x r1 r2 v, a.kind ≠ .Barrier x r1 r2 v := by
  have rt : ((∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ ∃ n, c.op = .GrowStack n) →
      ∀ x r1 r2 v, a.kind ≠ .Barrier x r1 r2 v := by
    intro ops x r1 r2 v hk
    obtain ⟨o, hr⟩ : ∃ o, c.r = .Ok o := by
      rcases rt_answer hc ne (ops.imp_right .inl) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩ <;> exact ⟨_, hr⟩
    obtain ⟨st, hs, hks, -⟩ := h.float hr
    have hlt := (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨c1, h1, or, -⟩ := I.get n a ha
    rw [hc] at h1
    cases h1
    subst hn
    cases or with
    | stepped _ hj _ _ => omega
    | @inCall lo b hb same _ =>
      rw [hs] at hb
      cases hb
      have h1 := same.1
      rw [hks, hk] at h1
      simp [skel] at h1
  have h' := h
  rcases h' with ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨cond, l, _, hop, -⟩
  · exact rt (.inr ⟨n, hop⟩)
  · exact rt (.inl ⟨_, n, hop, fun h => by cases h⟩)
  · exact rt (.inl ⟨_, n, hop, fun h => by cases h⟩)
  · exact jcc_notBarrier I hop ha hc

/-- **The step before a `Jcc`'s last, with no cold stub, is its `Branch`.** -/
theorem edge_before {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l)
    (hst : mach_verify.segprod.stub_at c.pB W.mf l = ok none) {n n' : Nat} {a : SymStep} (ha : steps[n]? = some a)
    (hc : W.C ci n = some c) (hc' : W.C ci n' = some c) (lt : n < n')
    (h0 : n = c.pB.steps.val.length) : ∃ cd t e, a.kind = .Branch cd t e := by
  obtain ⟨lo, b, hb, same⟩ := pushed_step I (jcc_noStep hop) ha hc
  obtain ⟨lo', b', hb', -⟩ := pushed_step I (jcc_noStep hop) (List.getElem?_eq_getElem (I.lt hc')) hc'
  rcases call_shape c hop with ⟨-, -, -, h4⟩ |
    ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, x, t, e, hks⟩ | ⟨_, h, -⟩⟩
  · obtain ⟨ks, k1, h⟩ := h4 hst
    obtain ⟨m, hj, hm⟩ := kind_at lo hb k1
    obtain ⟨m', hj', hm'⟩ := kind_at lo' hb' k1
    have hlen' := (List.getElem?_eq_some_iff.mp hm').1
    have hm0 : m = 0 := by omega
    subst hm0
    rcases h with rfl | ⟨x, t, e, rfl⟩ | ⟨_, x, t, e, _, _, rfl⟩
    · simp at hm
    · have hbk : b.kind = .Branch x t e := by simpa using hm.symm
      obtain ⟨t', e', hk⟩ := skel_branch (k := a.kind) (cd := x) (t := opt_verify.seg.NONE)
        (e := opt_verify.seg.NONE) (by rw [← same.1, hbk]; rfl)
      exact ⟨_, _, _, hk⟩
    · have hbk : b.kind = .Branch x t e := by simpa using hm.symm
      obtain ⟨t', e', hk⟩ := skel_branch (k := a.kind) (cd := x) (t := opt_verify.seg.NONE)
        (e := opt_verify.seg.NONE) (by rw [← same.1, hbk]; rfl)
      exact ⟨_, _, _, hk⟩
  · obtain ⟨m, hj, hm⟩ := kind_at lo hb k1
    have hm0 : m = 0 := by omega
    subst hm0
    have hbk : b.kind = .Branch x t e := by rcases hks with rfl | rfl <;> simpa using hm.symm
    obtain ⟨t', e', hk⟩ := skel_branch (k := a.kind) (cd := x) (t := opt_verify.seg.NONE)
      (e := opt_verify.seg.NONE) (by rw [← same.1, hbk]; rfl)
    exact ⟨_, _, _, hk⟩
  · rw [hst] at h
    cases Result.ok_injective h

/-- **The step of a jump's call is an `End`**: the producer goes over a `Jmp` to no cut, and refuses a `TailJmpInd` that
is no resolver's. -/
theorem jump_end (ne : NoErr (W.C ci)) {n : Nat} {a : SymStep} (ha : steps[n]? = some a) (hc : W.C ci n = some c)
    (h : (∃ l, c.op = .Jmp l) ∨ (∃ g, c.op = .TailJmpFunc g) ∨ ∃ r, c.op = .TailJmpInd r) : a.kind = .End := by
  have e := c.eq
  have np : ¬ PairOp c.op := by
    rintro (⟨_, _, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩) <;>
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h1.symm.trans h2
  have nst : ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
    intro k ws hr
    rw [hr] at e
    rcases h with ⟨l, h⟩ | ⟨g, h⟩ | ⟨r, h⟩ <;> rw [h] at e
    · obtain ⟨-, -, ⟨h, -⟩ | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_jmp e <;> cases h
    · exact absurd (BeamcProofs.RouteB.E2.one_op_tailJmpFunc e).1 (by simp)
    · unfold mach_verify.segprod.one_op at e
      simp at e
  obtain ⟨lo, b, hb, same⟩ := pushed_step I nst ha hc
  have h1 := same.1
  rw [isEnd_skel ((one_op_ie np c.eq).new n b lo hb).2] at h1
  exact kind_of_skel h1 fun _ _ _ e => by cases e

end Producer

/-! ## The walk -/

section Walk
variable {X : CutCtx World} {W : SegCalls} {eC : Nat → BitVec 64} {pin : EntryPin}
  {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
  {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c : Nat} {π π' : Nat → Nat} {i : Nat}
  {σs : FullMachine.State World} {σt : MachEv.State World}
  (hI : BeamcProofs.CertCheck.CutWalk.Inv X eC pin cm ma pw W c π i σs σt)
  (same : ∀ j < i, π' j = π j)
  (ne : ∀ ci : Usize, ci.val < X.segs.val.length → NoErr (W.C ci))
  (sf : ∀ (ci : Usize) (hs : ci.val < X.segs.val.length), SegFwd X.segs.val[ci.val])
  {Cut : Nat × Nat → Prop} {k' : Nat}
include hI same ne sf

/-- **`EmptyPos` at the boundary a macro step comes to**, from the walk's step before: that step is no call's empty
first one (`gone`), and at a `Jcc`'s `End Edge` the machine is at a cut point (`edge`). -/
theorem emptyPos_arrive
    (gone : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr → ∀ y ch, TgtPc X W pin ci σt y →
      tr[i]? = some (y.2.2.1.step.val, ch) → ∀ cl, W.C ci y.2.2.1.step.val = some cl → LeadCall cl →
        y.2.2.1.step.val ≠ cl.pB.steps.val.length)
    (ncl2_edge : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr → ∀ (hs : ci.val < X.segs.val.length) y ch
      (v : U32) a cl, TgtPc X W pin ci σt y → tr[i]? = some (y.2.2.1.step.val, ch) →
        X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a → W.C ci y.2.2.1.step.val = some cl →
        W.C ci v.val = some cl → y.2.2.1.step.val < v.val →
        (∀ cd t e, a.kind = .Branch cd t e → v.val = t.val ∧ ch = 0) →
        EdgeStep W cl v.val → ¬ Cut (k', 2))
    (edge : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr → ∀ (hs : ci.val < X.segs.val.length) y ch
      (v : U32) a cl, TgtPc X W pin ci σt y → tr[i]? = some (y.2.2.1.step.val, ch) →
        X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a → W.C ci y.2.2.1.step.val = some cl →
        W.C ci v.val = some cl → y.2.2.1.step.val < v.val → (EdgeStep W cl v.val ∨ HandlerClobStep W cl v.val) →
        (∀ cd t e, a.kind = .Branch cd t e → v.val = t.val ∧ ch = 0) →
        (EdgeStep W cl v.val → Cut (k', 1)) ∧ (HandlerClobStep W cl v.val → Cut (k', 2)))
    (ncl2_new : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr → ∀ (hs : ci.val < X.segs.val.length) y ch ch'
      (v : U32) a cl cl', TgtPc X W pin ci σt y → tr[i]? = some (y.2.2.1.step.val, ch) →
        tr[i + 1]? = some (v.val, ch') →
        X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a → W.C ci y.2.2.1.step.val = some cl →
        W.C ci v.val = some cl' → y.2.2.1.step.val < v.val → v.val = cl'.pB.steps.val.length → ¬ Cut (k', 2))
    (ncl2_other : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr → ∀ (hs : ci.val < X.segs.val.length) y ch
      (v : U32) cl, TgtPc X W pin ci σt y → tr[i]? = some (y.2.2.1.step.val, ch) →
        W.C ci y.2.2.1.step.val = some cl → W.C ci v.val = some cl → y.2.2.1.step.val < v.val →
        (TailRes W cl ∨ (¬ (y.2.2.1.step.val = cl.pB.steps.val.length ∧ LeadCall cl) ∧
          ¬ EdgeStep W cl v.val ∧ ¬ HandlerClobStep W cl v.val)) → ¬ Cut (k', 2)) :
    EmptyPos X W Cut c π' (i + 1) (k', 0) := by
  intro pi ci ar0 w0 tr hr n' ch' cl' h' hc'
  have hr' := hr
  obtain ⟨hcc, hA, ht, hlt, hch⟩ := hr'
  have hp : InvPath X c π i pi ci ar0 w0 tr :=
    ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
  obtain ⟨y, ch, hpc, hstep⟩ := at_inv hI hp
  have hpc' := hpc
  obtain ⟨-, hs, cl, _, -, I, hc, -⟩ := hpc'
  obtain ⟨_, _, r⟩ := ht
  obtain ⟨a, ha, lt, h⟩ := next_step I (ne ci hs) (sf ci hs) r hstep h' hc hc'
  obtain ⟨v, rfl⟩ : ∃ v : U32, n' = v.val := by
    obtain ⟨_, -, ⟨-, -, h⟩ | ⟨_, t, e, -, h⟩⟩ := armRun_succ r hstep h'
    · exact ⟨_, h⟩
    · split at h <;> exact ⟨_, h⟩
  refine ⟨fun _ => ?_, fun _ _ hc2 => ?_, fun h => absurd rfl h, fun h => by cases h⟩
  · rcases h with ⟨-, h⟩ | ⟨rfl, hb, h | h | h | ⟨lc, h⟩⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inl ⟨h, (edge pi ci ar0 w0 tr hr hs y ch v a _ hpc hstep ha hc hc' lt (.inl h) hb).1 h⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, (edge pi ci ar0 w0 tr hr hs y ch v a _ hpc hstep ha hc hc' lt (.inr h) hb).2 h⟩)))
    · exact (gone pi ci ar0 w0 tr hr y ch hpc hstep _ hc lc h).elim
  · rcases h with ⟨-, h⟩ | ⟨rfl, hb, h | h | h | ⟨lc, h⟩⟩
    · exact (ncl2_new pi ci ar0 w0 tr hr hs y ch ch' v a _ _ hpc hstep h' ha hc hc' lt h hc2).elim
    · exact (ncl2_other pi ci ar0 w0 tr hr hs y ch v _ hpc hstep hc hc' lt (.inl h) hc2).elim
    · exact (ncl2_edge pi ci ar0 w0 tr hr hs y ch v a _ hpc hstep ha hc hc' lt hb h hc2).elim
    · exact h
    · exact (gone pi ci ar0 w0 tr hr y ch hpc hstep _ hc lc h).elim

omit hI same in
/-- **`EmptyPos` past a `Barrier`** (a call with its return, a runtime call): no `Jcc` pushes one, and it is no call's
empty first step. It reads the producer's table and the path's trace alone, so it also serves where a callee returned
and no invariant of the caller is at hand (`WContract.resume`). -/
theorem emptyPos_barrier
    (tbl : ∀ (ci : Usize) (hs : ci.val < X.segs.val.length),
      BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (bar : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr → ∀ (hs : ci.val < X.segs.val.length) n ch a,
      tr[i]? = some (n, ch) → X.segs.val[ci.val].steps.val[n]? = some a → ∃ x r1 r2 v, a.kind = .Barrier x r1 r2 v)
    (ncl2 : ¬ Cut (k', 2)) :
    EmptyPos X W Cut c π' (i + 1) (k', 0) := by
  intro pi ci ar0 w0 tr hr n' ch' cl' h' hc'
  refine ⟨fun _ => ?_, fun _ _ h2 => absurd h2 ncl2, fun h => absurd rfl h, fun h => by cases h⟩
  have hr' := hr
  obtain ⟨-, -, ⟨_, hs, r⟩, hlt, -⟩ := hr'
  have I := tbl ci hs
  obtain ⟨⟨n, ch⟩, hstep⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a0, ha0, -⟩ := armRun_succ r hstep h'
  obtain ⟨cl, hc, -⟩ := I.get n a0 ha0
  obtain ⟨a, ha, lt, h⟩ := next_step I (ne ci hs) (sf ci hs) r hstep h' hc hc'
  obtain ⟨_, _, _, _, hk⟩ := bar pi ci ar0 w0 tr hr hs n ch a hstep ha
  rcases h with ⟨-, h⟩ | ⟨rfl, hb, h | h | h | ⟨lc, h⟩⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := h
    exact (jcc_notBarrier I hop ha hc _ _ _ _ hk).elim
  · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := h
    exact (jcc_notBarrier I hop ha hc _ _ _ _ hk).elim
  · exact (lead_notBarrier I (ne ci hs) lc ha hc h _ _ _ _ hk).elim

end Walk

/-! ## The machine -/

variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- A call with an empty step first, at its op (`leadCall_of`, the other way). -/
theorem leadOp_of {g : Nat} {s : MachEv.State World} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hop : opOf P s = some c.op) (hf : s.func = g) (ok' : CallOk (P.W g).p0 c) (h : LeadCall c) : LeadOp P s := by
  subst hf
  rcases h with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨cond, l, sb, h, hs⟩ <;> rw [h] at hop
  · exact .inl ⟨n, hop⟩
  · exact .inr (.inl ⟨n, hop⟩)
  · exact .inr (.inr (.inl ⟨n, hop⟩))
  · exact .inr (.inr (.inr ⟨sb, cond, l, hop, by rw [← stub_at_congr ok'.pb.2]; exact hs⟩))

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (hg : g < P.nfun) (F : FnFacts P g) (T : TableOf P g) (CL : CutLabels P g) {k k' : Nat} (hlt : k < k')
  (hin : InLen τ.len k') (hB : B P τ.st k') (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
include h0 hz thunk T CL hlt hin hB nB R

/-- **Where the walk's next call has an empty step first, the boundary has it** (`Leads`): the run comes to the call
before the next boundary. -/
theorem leads_call (hf : (τ.st k).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (lc : LeadCall c)
    (ok' : CallOk (P.W g).p0 c) {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry) :
    Leads P τ.st τ.len k := by
  obtain ⟨i, hki, hik, -, hsi, hri, hgo⟩ := reach_call h0 hz thunk T CL (Nat.le_of_lt hlt) hin
    (fun h => notB_of_passed R hlt h hB) R hf ha lc.not_label (R.out hf T.code ha fun f hf => by
      rcases lc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (rw [hf] at h; cases h))
  have hfi : (τ.st i).func = g := by rw [hsi]; exact hf
  have hpi : (τ.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  refine ⟨R.prop, i, hki, hin.le (Nat.le_of_lt hik), fun m a b => nB m a (by omega), ?_, ?_,
    leadOp_of (call_opAt c (by rw [hfi]; exact T.code) hpi) hfi ok' lc⟩
  · rintro ⟨i0, sb, hi0, hat, nobk⟩
    rcases Nat.lt_or_ge i0 k with h | h
    · exact R.stub ⟨i0, sb, h, hat, fun m a b => nobk m a (by omega)⟩
    · exact onGoto_noStub (hgo i0 h hi0).goto sb hat
  · rintro ⟨j, h1, h2, rs, -⟩
    exact hri ⟨j, h1, h2, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩

/-- **At a macro step the walk is past its call's empty first step.** `pos`: `EmptyPos`' second part at
`(k, E k)`. -/
theorem lead_gone {X : CutCtx World} (hX : X.func = g) {pin : EntryPin} {ci : Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (ht : TgtPc X (P.W g) pin ci (τ.st k) y)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    (lc : LeadCall c) (pos : E P τ.st τ.len k ≠ 0 → ¬ CutAt P τ.st (k, E P τ.st τ.len k) →
      y.2.2.1.step.val ≠ c.pB.steps.val.length) : y.2.2.1.step.val ≠ c.pB.steps.val.length := by
  intro hn
  obtain ⟨hf, _, c1, d, -, I, hc1, arm, -⟩ := ht
  rw [hc] at hc1
  cases hc1
  have ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry := by
    rcases arm with ⟨h, -⟩ | h | h
    · exact h
    · exact (lead_notTail lc h.1).elim
    · rcases h.1 with hE | hCl
      · exact (lead_notEdge lc (hn ▸ hE)).elim
      · have := hCl.2.2.1; omega
  have hl := leads_call h0 hz thunk T CL hlt hin hB nB R (hf.trans hX) lc (I.ok _ _ hc) ha
  have he : E P τ.st τ.len k = arr P τ.st k + 1 := by
    unfold E lead
    rw [if_pos hl]
  refine pos (by omega) (fun h => ?_) hn
  have h1 : E P τ.st τ.len k = arr P τ.st k := h.2
  omega

omit h0 hz thunk hg F T CL hlt hin hB nB R in
/-- For a non-stub `Jcc` call that ended at a cut edge, `handler_jcc` (`HandlerClobAt`) holds iff the call pushed
`[Branch, Float, End]` (length 3) rather than `[Branch, End]` (length 2). -/
private theorem jcc_handler_clob_iff {g : Nat} {s : MachEv.State World} (hf : s.func = g)
    (hcode : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) {cond : beamc_core.mach.Cond} {l : U32}
    (hop : c.op = .Jcc cond l) (hst : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none)
    (hok : CallOk (P.W g).p0 c)
    {ks : List opt_verify.seg.StepKind} (hk : kinds c.pA = kinds c.pB ++ (ks ++ [.End]))
    (hbk : BeamcProofs.CertCheck.JccSteps.BranchKinds ks)
    (hopS : opOf P s = some (.Jcc cond l)) (hpc : s.m.pc = c.pos.val) :
    (HandlerClobAt P s ↔ ∃ cd t e, ks = [.Branch cd t e, .Float]) ∧
    (∀ cd t e, ks = [.Branch cd t e, .Float] → t.val = c.pB.steps.val.length + 1) := by
  have heq := c.eq
  rw [hop] at heq
  unfold mach_verify.segprod.one_op at heq
  have hjcc : mach_verify.segprod.jcc c.pB (P.W g).mf c.arB c.pos c.sp cond l c.onPath c.first c.prev c.sub =
      ok (c.r, c.pA, c.arA, c.first', c.prev', c.sub') := by
    dsimp only at heq
    obtain ⟨b0, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
    by_cases hb0 : b0
    · rw [ite_eq_left hb0] at heq
      obtain ⟨r0, hr0, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
      have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
      have hlen := congrArg List.length hk
      simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
      rw [← e.2.1] at hlen; omega
    · rw [ite_eq_right hb0] at heq
      by_cases h2 : c.pos >= 2#usize
      · rw [ite_eq_left h2] at heq
        obtain ⟨i, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
        by_cases hri : c.pB.resolver_pos = i
        · rw [ite_eq_left hri] at heq
          obtain ⟨b1, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
          by_cases hb1 : b1
          · rw [ite_eq_left hb1] at heq
            obtain ⟨i1, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
            have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
            have hlen := congrArg List.length hk
            simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
            rw [← e.2.1] at hlen; omega
          · rw [ite_eq_right hb1] at heq
            obtain ⟨⟨r0, p1, ar1, f1, pr1, s1⟩, hx, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
            have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
            rcases e with ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩; exact hx
        · rw [ite_eq_right hri] at heq
          obtain ⟨⟨r0, p1, ar1, f1, pr1, s1⟩, hx, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
          have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
          rcases e with ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩; exact hx
      · rw [ite_eq_right h2] at heq
        obtain ⟨⟨r0, p1, ar1, f1, pr1, s1⟩, hx, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
        have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
        rcases e with ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩; exact hx
  unfold mach_verify.segprod.jcc at hjcc
  obtain ⟨st0, hst0, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
  have hst0' : st0 = none := by
    have := (BeamcProofs.CertCheck.SegprodTrace.stub_at_congr hok.pb.2 l).trans hst
    exact Result.ok_injective (hst0.symm.trans this)
  subst hst0'
  obtain ⟨c1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
  by_cases hc1 : c1 = mach_verify.segprod.NOPOS
  · rw [if_pos hc1] at hjcc
    have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
    have hlen := congrArg List.length hk
    simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
    rw [← e.2.1] at hlen; omega
  · rw [if_neg hc1] at hjcc
    obtain ⟨⟨p1, mf1, fold⟩, hfold, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
    have hp1_eq : p1 = c.pB ∧ mf1 = (P.W g).mf := by
      by_cases hgt : c.pos > 0#usize
      · rw [ite_eq_left hgt] at hfold
        obtain ⟨beq, -, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
        by_cases hbe : beq
        · rw [ite_eq_left hbe] at hfold
          obtain ⟨i, -, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
          obtain ⟨mo, -, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
          obtain ⟨⟨p2, b1⟩, hp2, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
          have hp2_eq : p2 = c.pB := by
            cases mo <;> first
              | (have e := Result.ok_injective hp2; simp only [Prod.mk.injEq] at e; exact e.1.symm)
              | (obtain ⟨b2, -, hp2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp2
                 have e := Result.ok_injective hp2; simp only [Prod.mk.injEq] at e; exact e.1.symm)
          have e := Result.ok_injective hfold; simp only [Prod.mk.injEq] at e
          exact ⟨e.1.symm.trans hp2_eq, e.2.1.symm⟩
        · rw [ite_eq_right hbe] at hfold
          have e := Result.ok_injective hfold; simp only [Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.1.symm⟩
      · rw [ite_eq_right hgt] at hfold
        have e := Result.ok_injective hfold; simp only [Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.1.symm⟩
    rcases hp1_eq with ⟨rfl, rfl⟩
    simp only at hjcc
    cases hfold_b : fold with
    | true =>
      rw [hfold_b] at hjcc
      obtain ⟨i, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
      have hlen := congrArg List.length hk
      simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
      rw [← e.2.1] at hlen; omega
    | false =>
      rw [hfold_b] at hjcc
      obtain ⟨exc, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨n0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨⟨f0, ar1⟩, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨i0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨⟨c0, ar2⟩, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨⟨r1, p2⟩, hp2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hp2 with ⟨hr1, rfl⟩ | ⟨val1, hr1, hv1, hp2_s, -⟩
      · rw [hr1] at hjcc
        obtain ⟨cf1, hcf1, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hcf1' : cf1 = .Break (core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE) := by
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; exact hcf1.symm
        subst hcf1'
        obtain ⟨r0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
        have hlen := congrArg List.length hk
        simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
        rw [← e.2.1] at hlen; omega
      · have hlen2 : p2.steps.val.length = c.pB.steps.val.length + 1 := by
          rw [hp2_s]; simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hr1] at hjcc
        obtain ⟨cf1, hcf1, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hcf1' : cf1 = .Continue val1 := by
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; exact hcf1.symm
        subst hcf1'
        obtain ⟨p3, hp3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hlen3_rest : p3.steps.val.length = p2.steps.val.length ∧ BeamcProofs.CertCheck.SegprodTrace.Rest p2 p3 := by
          split at hp3
          · obtain ⟨_, -, hp3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp3
            have e3 := Result.ok_injective hp3
            rw [← e3]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
          · have e3 := Result.ok_injective hp3
            rw [← e3]; exact ⟨rfl, .refl _⟩
        have hlen3 : p3.steps.val.length = p2.steps.val.length := hlen3_rest.1
        obtain ⟨⟨p4, first1⟩, hp4, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hlm4 := BeamcProofs.CertCheck.SegprodTrace.link_mono hp4
        have hlen4 : p4.steps.val.length = p3.steps.val.length := hlm4.2.1
        have hrest4 : BeamcProofs.CertCheck.SegprodTrace.Rest (P.W g).p0 p4 :=
          hok.pb.2.trans ((BeamcProofs.CertCheck.SegprodTrace.push_step_ext hp2).rest.trans (hlen3_rest.2.trans hlm4.2.2.1))
        obtain ⟨c1', -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        by_cases hc1' : c1' != opt_verify.seg.NONE
        · rw [ite_eq_left hc1'] at hjcc
          obtain ⟨⟨mf2, hb⟩, hhb, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          have hiff : HandlerClobAt P s ↔ hb = true := by
            unfold HandlerClobAt
            constructor
            · rintro ⟨-, h5, q, hq, hca, hres⟩
              have h5' : c.pos ≥ 5#usize := by change 5 ≤ c.pos.val; omega
              rw [ite_eq_left h5'] at hhb
              obtain ⟨i1, hi1, hhb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hhb
              have hiq : i1 = q := UScalar.eq_of_val_eq (by
                have hsub := UScalar.sub_equiv c.pos 5#usize
                rw [hi1] at hsub; simp at hsub; omega)
              subst hiq
              obtain ⟨mo, hmo, hhb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hhb
              obtain ⟨b0, hb0, hhb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hhb
              have he := Result.ok_injective hhb; simp only [Prod.mk.injEq] at he
              rw [← he.2]
              rw [hf] at hres
              obtain ⟨hopM, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres
              cases mo with
              | CallRt rs n =>
                cases rs with
                | ApplyMfa =>
                  have hr4_sym : BeamcProofs.CertCheck.SegprodTrace.Rest p4 (P.W g).p0 :=
                    ⟨hrest4.ri.symm, hrest4.labelPos.symm, hrest4.isCut.symm, hrest4.frame.symm⟩
                  exact Result.ok_injective (hb0.symm.trans (BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr hr4_sym hres))
                | _ =>
                  obtain ⟨n0, hn0⟩ := hca
                  rw [hf] at hn0
                  obtain ⟨hlt_mo, rfl_mo⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
                  rw [List.getElem?_eq_getElem hlt_mo, ← rfl_mo] at hn0; cases hn0
              | _ =>
                obtain ⟨n0, hn0⟩ := hca
                rw [hf] at hn0
                obtain ⟨hlt_mo, rfl_mo⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
                rw [List.getElem?_eq_getElem hlt_mo, ← rfl_mo] at hn0; cases hn0
            · intro hbt
              subst hbt
              refine ⟨⟨cond, l, hopS, by rw [hf]; exact hst⟩, ?_⟩
              by_cases h5' : c.pos ≥ 5#usize
              · rw [ite_eq_left h5'] at hhb
                obtain ⟨i1, hi1, hhb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hhb
                obtain ⟨mo, hmo, hhb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hhb
                obtain ⟨b0, hb0, hhb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hhb
                have he := Result.ok_injective hhb; simp only [Prod.mk.injEq] at he
                rw [he.2] at hb0
                have hi1_val : i1.val = s.m.pc - 5 := by
                  have hsub := UScalar.sub_equiv c.pos 5#usize
                  rw [hi1] at hsub; simp at hsub; rw [hpc]; omega
                refine ⟨by change 5 ≤ s.m.pc; rw [hpc]; exact h5', i1, hi1_val, ?_, ?_⟩
                · rw [hf]
                  cases mo with
                  | CallRt rs n =>
                    cases rs with
                    | ApplyMfa =>
                      obtain ⟨hlt_mo, rfl_mo⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
                      exact ⟨n, by rw [List.getElem?_eq_getElem hlt_mo, ← rfl_mo]⟩
                    | _ => cases Result.ok_injective hb0
                  | _ => cases Result.ok_injective hb0
                · rw [hf]
                  cases mo with
                  | CallRt rs n =>
                    cases rs with
                    | ApplyMfa =>
                      exact BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr hrest4 hb0
                    | _ => cases Result.ok_injective hb0
                  | _ => cases Result.ok_injective hb0
              · rw [ite_eq_right h5'] at hhb
                have he := Result.ok_injective hhb; simp at he
          rw [hiff]
          cases hb with
          | true =>
            simp only [uncurry_apply_pair, ↓reduceIte] at hjcc
            obtain ⟨i1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨v0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨⟨r1', p5⟩, hp5, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            simp only [uncurry_apply_pair] at hjcc
            rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hp5 with ⟨hr1', rfl⟩ | ⟨val2', hr1', hval2', hp5_s, -⟩
            · rw [hp5, bind_ok] at hjcc
              simp only [uncurry_apply_pair, hr1'] at hjcc
              obtain ⟨cf2, hcf2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have hcf2' : cf2 = .Break (core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE) := by
                simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; exact hcf2.symm
              subst hcf2'
              obtain ⟨r0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
              have hlen := congrArg List.length hk
              simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
              rw [← e.2.1, hlen4, hlen3, hlen2] at hlen
              rcases hbk with ⟨_, _, _, rfl | rfl⟩ <;> (simp only [List.length_cons, List.length_nil] at hlen; omega)
            · have hlen5 : p5.steps.val.length = p4.steps.val.length + 1 := by
                rw [hp5_s]; simp only [List.length_append, List.length_cons, List.length_nil]
              rw [hr1'] at hjcc
              obtain ⟨cf2, hcf2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have hcf2' : cf2 = .Continue val2' := by
                simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; exact hcf2.symm
              subst hcf2'
              obtain ⟨⟨r2, p6⟩, hp6, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              simp only [uncurry_apply_pair] at hjcc
              obtain ⟨cf3, hcf3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              cases cf3 with
              | Break res =>
                dsimp only at hjcc
                obtain ⟨r3, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
                cases r2 with
                | Err e2 =>
                  have hp6_eq : p6 = p5 :=
                    BeamcProofs.CertCheck.JccSteps.edge_err (first := opt_verify.seg.NONE) (prev := opt_verify.seg.NONE) hp6
                  have hl1 : (kinds c.pA).getLast? = some .End := by
                    rw [hk, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
                  have hl2 : (kinds c.pA).getLast? = some .Float := by
                    rw [← e.2.1, hp6_eq]
                    simp [kinds, hp5_s, fresh]
                  rw [hl1] at hl2; cases hl2
                | Ok v2 =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
              | Continue val3 =>
                have hr2 : r2 = .Ok val3 := by
                  cases r2 with
                  | Ok v2 => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; rw [hcf3]
                  | Err e2 => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
                have hlen6 : p6.steps.val.length = p5.steps.val.length + 1 := by
                  have hkp := (BeamcProofs.CertCheck.JccSteps.edge_push hp6 hr2).2.1
                  have hl := congrArg List.length hkp
                  simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hl
                  exact hl
                dsimp only at hjcc
                obtain ⟨i2, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨⟨ss, imb⟩, himb, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨i3, hi3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨⟨ss1, imb1⟩, himb1, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨sk, hsk, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨i4, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨v2, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                obtain ⟨sub1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
                have e' := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e'
                have hpa : c.pA.steps = imb1 { ss1 with kind := sk } := congrArg (·.steps) e'.2.1.symm
                obtain ⟨-, h_imb_eq⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok himb
                obtain ⟨h_i3_lt, h_imb1_eq⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok himb1
                have hpa_len : c.pA.steps.val.length = p6.steps.val.length := by
                  rw [hpa, h_imb1_eq, List.length_set, h_imb_eq, List.length_set]
                have hlen_tot : c.pA.steps.val.length = c.pB.steps.val.length + 3 := by omega
                rcases hbk with ⟨cd, t, e, rfl | rfl⟩
                · have hlen := congrArg List.length hk
                  simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
                  omega
                · refine ⟨⟨fun _ => ⟨cd, t, e, rfl⟩, fun _ => rfl⟩, ?_⟩
                  intro cd' t' e' hks_eq
                  simp only [List.cons.injEq, and_true] at hks_eq
                  cases hks_eq
                  have hval2_eq : val2'.val = c.pB.steps.val.length + 1 := by omega
                  have h_i3_eq : i3.val = c.pB.steps.val.length := by
                    have h_val : val1.val = c.pB.steps.val.length := by
                      rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hp2 with ⟨h, -⟩ | ⟨v', h, hv, -⟩
                      · rw [hr1] at h; cases h
                      · rw [hr1] at h; cases h; exact hv
                    have hcast : i3.val = val1.val := by
                      have hb1 : val1.val < 2 ^ 32 := val1.hBounds
                      have hi3_eq := Result.ok_injective hi3
                      rw [← hi3_eq, UScalar.cast_val_eq .Usize val1]
                      change val1.val % 2 ^ System.Platform.numBits = val1.val
                      refine Nat.mod_eq_of_lt ?_
                      cases System.Platform.numBits_eq with
                      | inl h => rw [h]; exact hb1
                      | inr h => rw [h]; exact Nat.lt_trans hb1 (by decide)
                    omega
                  have hget : c.pA.steps.val[c.pB.steps.val.length]? = some { ss1 with kind := sk } := by
                    rw [hpa, h_imb1_eq, ← h_i3_eq, List.getElem?_set_self h_i3_lt]
                  obtain ⟨m0, hm0, hkm0⟩ := kind_at (Nat.le_refl _) hget hk
                  have hm0_0 : m0 = 0 := by omega
                  subst hm0_0
                  simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hkm0
                  cases hsk_k : ss1.kind with
                  | Branch i4' _ i5' =>
                    rw [hsk_k] at hsk; dsimp only at hsk
                    have hsk' : sk = .Branch i4' val2' i5' := (Result.ok_injective hsk).symm
                    rw [hsk'] at hkm0
                    cases hkm0
                    exact hval2_eq
                  | Float => rw [hsk_k] at hsk; dsimp only at hsk; rw [← Result.ok_injective hsk] at hkm0; cases hkm0
                  | Stutter => rw [hsk_k] at hsk; dsimp only at hsk; rw [← Result.ok_injective hsk] at hkm0; cases hkm0
                  | Barrier _ _ _ _ => rw [hsk_k] at hsk; dsimp only at hsk; rw [← Result.ok_injective hsk] at hkm0; cases hkm0
                  | Gc _ _ _ _ => rw [hsk_k] at hsk; dsimp only at hsk; rw [← Result.ok_injective hsk] at hkm0; cases hkm0
                  | Join => rw [hsk_k] at hsk; dsimp only at hsk; rw [← Result.ok_injective hsk] at hkm0; cases hkm0
                  | End => rw [hsk_k] at hsk; dsimp only at hsk; rw [← Result.ok_injective hsk] at hkm0; cases hkm0
          | false =>
            simp only [uncurry_apply_pair] at hjcc
            rw [ite_eq_right (by decide)] at hjcc
            obtain ⟨⟨r2, p5⟩, hp5, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            simp only [uncurry_apply_pair] at hjcc
            obtain ⟨cf2, hcf2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            cases cf2 with
            | Break res =>
              dsimp only at hjcc
              obtain ⟨r3, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
              cases r2 with
              | Err e2 =>
                have hp5_eq := BeamcProofs.CertCheck.JccSteps.edge_err (first := opt_verify.seg.NONE) (prev := opt_verify.seg.NONE) hp5
                have hlen := congrArg List.length hk
                simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
                rw [← e.2.1, hp5_eq, hlen4, hlen3, hlen2] at hlen
                rcases hbk with ⟨_, _, _, rfl | rfl⟩ <;> (simp only [List.length_cons, List.length_nil] at hlen; omega)
              | Ok v2 =>
                simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            | Continue val2 =>
              have hr2 : r2 = .Ok val2 := by
                cases r2 with
                | Ok v2 => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; rw [hcf2]
                | Err e2 => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
              have hlen5 : p5.steps.val.length = p4.steps.val.length + 1 := by
                have hkp := (BeamcProofs.CertCheck.JccSteps.edge_push hp5 hr2).2.1
                have hl := congrArg List.length hkp
                simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hl
                exact hl
              dsimp only at hjcc
              obtain ⟨i1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨⟨ss, imb⟩, himb, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨sk, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨i2, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨v1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨sub1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have e' := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e'
              obtain ⟨-, h_imb_eq⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok himb
              have hpa_len : c.pA.steps.val.length = p5.steps.val.length := by
                rw [congrArg (·.steps) e'.2.1.symm, h_imb_eq, List.length_set]
              have hlen_tot : c.pA.steps.val.length = c.pB.steps.val.length + 2 := by omega
              rcases hbk with ⟨cd, t, e, rfl | rfl⟩
              · refine ⟨⟨(fun h => by cases h), (fun ⟨_, _, _, h⟩ => by cases h)⟩, (fun _ _ _ h => by cases h)⟩
              · have hlen := congrArg List.length hk
                simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
                omega
        · rw [ite_eq_right hc1'] at hjcc
          obtain ⟨v, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          obtain ⟨sub1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          obtain ⟨i1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          obtain ⟨sub2, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
          have hlen := congrArg List.length hk
          simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at hlen
          rw [← e.2.1, hlen4, hlen3, hlen2] at hlen
          rcases hbk with ⟨_, _, _, rfl | rfl⟩ <;> (simp only [List.length_cons, List.length_nil] at hlen; omega)

include hg F in
/-- **At a `Jcc`'s `End Edge` the machine is at a cut** after a macro step from an earlier step of the same call. -/
theorem edge_atCut {pin : EntryPin} {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {v : U32} {ch : Nat}
    {a : SymStep} (ha : (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    (hc' : (P.W g).C ci v.val = some c) (lt : y.2.2.1.step.val < v.val) (es : EdgeStep (P.W g) c v.val)
    (hch : ∀ cd t e, a.kind = .Branch cd t e → v.val = t.val ∧ ch = 0)
    (arm : ∀ cd t e cond l b, a.kind = .Branch cd t e → c.op = .Jcc cond l →
      (τ.st k).m.condition cond = some b → b = decide (ch = 0))
    (back : ∀ cond l sb, c.op = .Jcc cond l → mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) →
      AtBack P (τ.st k') sb ∧ StubBack P τ.st k' ∧ ¬ HandlerClobArr P τ.st k' ∧ (τ.st k').func = g)
    (ncl : ¬ HandlerClobStep (P.W g) c y.2.2.1.step.val) :
    AtCut P (τ.st k') ∧ Arrived P τ.st k' ∧ ¬ HandlerClobArr P τ.st k' := by
  have ht' := ht
  obtain ⟨hf, _, c1, d, -, I, hc1, pos, -⟩ := ht'
  rw [hc] at hc1
  cases hc1
  have hf0 := hf.trans F.func
  obtain ⟨cond, l, hop⟩ := es.2.1
  -- the walk at the edge
  let y' : BeamcProofs.RouteB.Checker.Walk.WState := (y.1, y.2.1, { y.2.2.1 with step := v }, y.2.2.2)
  obtain ⟨a', ha'⟩ : ∃ a', (P.X g).segs.val[ci.val].steps.val[y'.2.2.1.step.val]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (I.lt hc')⟩
  have hk' := edge_end I ha' es hc'
  have hcy : (P.W g).C ci y'.2.2.1.step.val = some c := hc'
  have hltC : c.pB.steps.val.length < c.pA.steps.val.length := by
    obtain ⟨lo, b, hb, -⟩ := pushed_step I (jcc_noStep hop) ha' hc'
    exact Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨o, hst⟩ := jcc_stub c hop hltC
  have hst0 := (stub_at_congr (I.ok _ _ hc).pb.2 l).symm.trans hst
  cases o with
  | some sb =>
    obtain ⟨hb, hsb, hnh, hf'⟩ := back cond l sb hop hst0
    have hat := (edgeAt_atCut F hg hs I hf' hcy (EdgeAtPc.edgeAt_back F hs I ha' hk' hcy hop hf' hst0 hb)).1
    exact ⟨hat, .inl hsb, hnh⟩
  | none =>
    -- the step before is the `Branch`
    have h0_eq : y.2.2.1.step.val = c.pB.steps.val.length := by
      obtain ⟨lo_a, b_a, hb_a, -⟩ := pushed_step I (jcc_noStep hop) ha hc
      obtain ⟨lo_b, b_b, hb_b, -⟩ := pushed_step I (jcc_noStep hop) ha' hc'
      rcases call_shape c hop with ⟨-, -, -, h4⟩ |
        ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, x, t, e, hks⟩ | ⟨_, h, -⟩⟩
      · obtain ⟨ks, k1, h⟩ := h4 hst
        obtain ⟨m', hj', hm'⟩ := kind_at lo_b hb_b k1
        obtain ⟨-, -, b_e, hb_e, hke⟩ := es
        rw [hb_b] at hb_e
        cases hb_e
        have hmem : b_b.kind ∈ ks := List.mem_of_getElem? hm'
        rcases h with rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp [hke] at hmem
      · obtain ⟨m, hj, hm⟩ := kind_at lo_a hb_a k1
        obtain ⟨m', hj', hm'⟩ := kind_at lo_b hb_b k1
        obtain ⟨hes, -, b_e, hb_e, hke⟩ := es
        rw [hb_b] at hb_e
        cases hb_e
        have hlt_y : y.2.2.1.step.val < y'.2.2.1.step.val := lt
        have hmlt : m < m' := by omega
        rcases hks with rfl | rfl
        · have hm1 : m' = 1 := by
            have := (List.getElem?_eq_some_iff.mp hm').1
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            by_cases h0 : m' = 0
            · subst h0; simp [hke] at hm'
            · omega
          omega
        · have hm2 : m' = 2 := by
            have := (List.getElem?_eq_some_iff.mp hm').1
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            by_cases h0 : m' = 0
            · subst h0; simp [hke] at hm'
            · by_cases h1 : m' = 1
              · subst h1; simp [hke] at hm'
              · omega
          by_cases hm0 : m = 0
          · omega
          · exfalso
            have hm1 : m = 1 := by omega
            subst hm1 hm2
            have heq : y.2.2.1.step.val + 1 = y'.2.2.1.step.val := by omega
            exact ncl ⟨hes, ⟨cond, l, hop⟩, hj, b_a, b_b, hb_a, by simpa using hm.symm, heq ▸ hb_b, hke⟩
      · rw [hst] at h
        cases Result.ok_injective h
    obtain ⟨cd, t, e, hk⟩ := edge_before I hop hst ha hc hc' lt h0_eq
    have hz0 : ch = 0 := (hch cd t e hk).2
    have ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry := by
      rcases pos with ⟨h, -⟩ | h | h
      · exact h
      · obtain ⟨⟨-, h, -⟩, -⟩ := h
        exact (h.ne_jcc _ _ hop).elim
      · rcases h.1 with hE | hCl
        · rw [edge_end I ha hE hc] at hk
          cases hk
        · obtain ⟨hd, -, -, b, -, hb, hkb, -⟩ := hCl
          obtain ⟨-, b', hb', same⟩ := pushed_step I (fun _ _ hr => by rw [hd] at hr; cases hr) ha hc
          rw [hb] at hb'
          cases hb'
          have hka : a.kind = .Float := kind_of_skel (by have h1 := same.1; rw [hkb] at h1; exact h1) fun _ _ _ e => by cases e
          rw [hka] at hk
          cases hk
    obtain ⟨-, i, rfl, hsi, hopi, hcd⟩ := branch_at h0 hz thunk hg T CL hlt hin hB nB R hf0 hs hc hop hst0 ha0
      (taken := true) (fun b hb => by rw [arm cd t e cond l b hk hop hb, hz0]; rfl)
    have hstep := τ.step i hin
    have hfi : (τ.st i).func = g := by rw [hsi]; exact hf0
    have hf' : (τ.st (i + 1)).func = g := by
      obtain ⟨q, -, e⟩ := step_jccTaken (by rw [hfi]; exact T.code) hopi hcd hstep
      rw [e]
      exact hfi
    have hat := (edgeAt_atCut F hg hs I hf' hcy (EdgeAtPc.edgeAt_taken F hs I ha' hk' hcy hop hf' hstep hopi hcd hst0)).1
    have hpr : Produced P (τ.st i) := by
      unfold Produced; rw [hfi]
      exact ⟨hg, ci, hs, _, c, I.lt hc, hc, by rw [hsi]; rfl, fun _ h => by rw [hop] at h; cases h⟩
    have hnh : ¬ HandlerClobAt P (τ.st i) := by
      obtain ⟨-, b, hb, hkb⟩ := es.2
      obtain ⟨-, _, ks, _, _, hl, hk1, hj, -⟩ := BeamcProofs.CertCheck.JccSteps.jcc_end c hop
        (Nat.le_of_lt (by rw [h0_eq] at lt; exact lt : c.pB.steps.val.length < y'.2.2.1.step.val)) hb hkb
      rcases hl with ⟨-, -, hbk⟩ | ⟨sb', hs', -⟩
      · intro hclA
        have hjc := jcc_handler_clob_iff hfi T.code c hop hst0 (I.ok _ _ hc) hk1 hbk hopi (by rw [hsi]; rfl)
        obtain ⟨cd0, t0, e0, hks⟩ := hjc.1.mp hclA
        have ht0 := hjc.2 cd0 t0 e0 hks
        subst hks
        obtain ⟨lo_a, b_a, hb_a, same_a⟩ := pushed_step I (jcc_noStep hop) ha hc
        obtain ⟨m0, hm0, hkm0⟩ := kind_at lo_a hb_a hk1
        have hm0_0 : m0 = 0 := by omega
        subst hm0_0
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hkm0
        have hvt : v.val = t0.val := by
          have ht_ne : t ≠ opt_verify.seg.NONE := by
            have := I.lt hc'; have := I.cap; have := (hch cd t e hk).1; intro heq; rw [heq] at this; omega
          rcases I.arm_keep _ _ _ _ cd0 t0 e0 cd t e ha hc hb_a hkm0.symm hk ht_ne with h | ⟨_, h⟩
          · rw [← h]; exact (hch cd t e hk).1
          · exfalso
            have hv := (hch cd t e hk).1
            have := h c (by rw [← hv]; exact hc')
            omega
        simp only [List.length_cons, List.length_nil] at hj
        dsimp only [y'] at hj
        omega
      · rw [hst] at hs'; cases Result.ok_injective hs'
    refine ⟨hat, ?_, ?_⟩
    · refine Or.inr (Or.inr (Or.inl ⟨i, rfl, hpr, ?_, ?_, ?_, ?_⟩))
      · intro _ h; unfold opOf at h; rw [hopi] at h; cases h
      · intro _ h; unfold opOf at h; rw [hopi] at h; cases h
      · intro _ h; unfold opOf at h; rw [hopi] at h; cases h
      · refine EmptySteps.frames_le_step hstep ?_
        rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
        · rw [hopi] at h; cases h
        · rw [hopi] at h; cases h
    · rintro ⟨i', h', hcl, -⟩
      obtain rfl : i' = i := by omega
      exact hnh hcl

variable {eC : Nat → BitVec 64} {pin : EntryPin} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm}
  {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa} {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c : Nat}
  {π π' : Nat → Nat} {i : Nat} {σs : FullMachine.State World}

omit hB nB in
/-- **The run comes to the op of the walk's next call**, a `FrameExit` too (`reach_call`). -/
theorem reach_op (stop : ¬ ∀ m, k ≤ m → m < k' → Passed P τ.st m) (hf : (τ.st k).func = g)
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (nl : ∀ l, c.op ≠ .Label l) {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) c.entry) :
    ∃ i, k ≤ i ∧ i < k' ∧ τ.st i = movePc (τ.st k) c.pos.val := by
  have go : ¬ InRes P τ.st k → ∃ i, k ≤ i ∧ i < k' ∧ τ.st i = movePc (τ.st k) c.pos.val := fun out => by
    obtain ⟨i, h1, h2, -, h3, -⟩ := reach_call h0 hz thunk T CL (Nat.le_of_lt hlt) hin stop R hf ha nl out
    exact ⟨i, h1, h2, h3⟩
  by_cases hx : ∃ f, c.op = .FrameExit f
  swap
  · exact go (R.out hf T.code ha fun f h => hx ⟨f, h⟩)
  have a' := ha
  generalize hy : c.entry = y at a'
  generalize hz' : ((τ.st k).m.pc, d) = z at a'
  cases a' with
  | refl =>
    have hpi : (τ.st k).m.pc = c.pos.val := by
      rw [← hy] at hz'
      exact congrArg Prod.fst hz'
    exact ⟨k, Nat.le_refl k, hlt, by rw [← hpi]; rfl⟩
  | goto c' hx' hr _ _ _ _ =>
    subst hx'
    refine go (R.res c'.op ?_ (goto_notExit c' hr))
    have e : (τ.st k).m.pc = c'.pos.val := congrArg Prod.fst hz'
    unfold opOf MachEv.Prog.opAt
    rw [hf, T.code, e]
    exact c'.atOp

omit h0 hz thunk T CL hlt hin hB nB R in
private theorem resolver_handler_call_ind3 {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {rpos : Usize}
    (h : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true) :
    ∃ reg n, mf.ops.val[rpos.val + 3]? = some (.CallInd reg n) := by
  unfold mach_verify.segprod.resolver_handler_call_at at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨mo2, hmo2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hmo2_get : mf.ops.val[rpos.val + 3]? = some mo2 := by
      rw [alloc.vec.Vec.index_slice_index] at hmo2
      obtain ⟨hlt4, eop4⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo2
      have a := UScalar.add_equiv rpos 3#usize
      rw [hi4] at a; simp at a
      rw [show rpos.val + 3 = i4.val by omega]
      change mf.ops.slice.val[i4.val]? = some mo2
      rw [List.getElem?_eq_getElem hlt4, ← eop4]
    obtain ⟨⟨_, call_ok⟩, hcall, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h; swap; · cases Result.ok_injective h
    split at h; swap; · cases Result.ok_injective h
    rename_i hct
    cases mo2 <;> simp only [Result.ok.injEq, Prod.mk.injEq] at hcall
    case CallInd reg n => exact ⟨reg, n, hmo2_get⟩
    all_goals exact absurd (hcall.2 ▸ hct) (by decide)

omit h0 hz thunk hg F T CL hlt hin hB nB R in
private theorem jcc_cut_ne_noEnd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {cond : beamc_core.mach.Cond} {l cc : U32}
    (heq : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub'))
    (hst : mach_verify.segprod.stub_at p mf l = ok none)
    (hcc : mach_verify.segprod.cut_of p l = ok cc) (hne : cc ≠ opt_verify.seg.NONE)
    (hlen : p.steps.val.length < p'.steps.val.length)
    (hne_err : ∀ err, r = .Err err → err = 0#u16)
    (hnoEnd : BeamcProofs.CertCheck.JccSteps.NoEnd p p') : False := by
  have hjcc : mach_verify.segprod.jcc p mf ar pos sp cond l onPath first prev sub =
      ok (r, p', ar', first', prev', sub') := by
    unfold mach_verify.segprod.one_op at heq
    dsimp only at heq
    obtain ⟨b0, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
    by_cases hb0 : b0
    · rw [ite_eq_left hb0] at heq
      obtain ⟨r0, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
      have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
      rw [← e.2.1] at hlen; omega
    · rw [ite_eq_right hb0] at heq
      by_cases h2 : pos >= 2#usize
      · rw [ite_eq_left h2] at heq
        obtain ⟨i, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
        by_cases hri : p.resolver_pos = i
        · rw [ite_eq_left hri] at heq
          obtain ⟨b1, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
          by_cases hb1 : b1
          · rw [ite_eq_left hb1] at heq
            obtain ⟨i1, -, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
            have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
            rw [← e.2.1] at hlen; omega
          · rw [ite_eq_right hb1] at heq
            obtain ⟨⟨r0, p1, ar1, f1, pr1, s1⟩, hx, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
            have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
            rcases e with ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩; exact hx
        · rw [ite_eq_right hri] at heq
          obtain ⟨⟨r0, p1, ar1, f1, pr1, s1⟩, hx, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
          have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
          rcases e with ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩; exact hx
      · rw [ite_eq_right h2] at heq
        obtain ⟨⟨r0, p1, ar1, f1, pr1, s1⟩, hx, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp heq
        have e := Result.ok_injective heq; simp only [Prod.mk.injEq] at e
        rcases e with ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl⟩; exact hx
  unfold mach_verify.segprod.jcc at hjcc
  obtain ⟨st0, hst0, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
  have hst0' : st0 = none := Result.ok_injective (hst0.symm.trans hst)
  subst hst0'
  obtain ⟨c1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
  by_cases hc1 : c1 = mach_verify.segprod.NOPOS
  · rw [ite_eq_left hc1] at hjcc
    have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
    rw [← e.2.1] at hlen; omega
  · rw [ite_eq_right hc1] at hjcc
    obtain ⟨⟨p1, mf1, fold⟩, hfold, hjcc'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
    have hp1_eq : p1 = p ∧ mf1 = mf := by
      by_cases hgt : pos > 0#usize
      · rw [ite_eq_left hgt] at hfold
        obtain ⟨beq, -, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
        by_cases hbe : beq
        · rw [ite_eq_left hbe] at hfold
          obtain ⟨i, -, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
          obtain ⟨mo, -, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
          obtain ⟨⟨p2, b1⟩, hp2, hfold⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfold
          have hp2_eq : p2 = p := by
            cases mo <;> first
              | (have e := Result.ok_injective hp2; simp only [Prod.mk.injEq] at e; exact e.1.symm)
              | (obtain ⟨b2, -, hp2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp2
                 have e := Result.ok_injective hp2; simp only [Prod.mk.injEq] at e; exact e.1.symm)
          have e := Result.ok_injective hfold; simp only [Prod.mk.injEq] at e
          exact ⟨e.1.symm.trans hp2_eq, e.2.1.symm⟩
        · rw [ite_eq_right hbe] at hfold
          have e := Result.ok_injective hfold; simp only [Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.1.symm⟩
      · rw [ite_eq_right hgt] at hfold
        have e := Result.ok_injective hfold; simp only [Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.1.symm⟩
    rcases hp1_eq with ⟨rfl, rfl⟩
    dsimp only at hjcc'
    have hjcc := hjcc'
    clear hjcc'
    cases hfold_b : fold with
    | true =>
      rw [hfold_b] at hjcc
      obtain ⟨i, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
      rw [← e.2.1] at hlen; omega
    | false =>
      rw [hfold_b] at hjcc
      obtain ⟨exc, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨n0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨⟨f0, ar1⟩, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨i0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨⟨c0, ar2⟩, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      obtain ⟨⟨r1, p2⟩, hp2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
      rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hp2 with ⟨hr1, rfl⟩ | ⟨val1, hr1, hv1, hp2_s, -⟩
      · obtain ⟨⟨r1', p2'⟩, hp2', hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have e_hp2 := Result.ok_injective (hp2'.symm.trans hp2)
        simp only [Prod.mk.injEq] at e_hp2
        rcases e_hp2 with ⟨rfl, rfl⟩
        rw [hr1] at hjcc
        obtain ⟨cf1, hcf1, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hcf1' : cf1 = .Break (core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE) := by
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; exact hcf1.symm
        subst hcf1'
        obtain ⟨r0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
        rw [← e.2.1] at hlen; omega
      · rw [hr1] at hjcc
        obtain ⟨cf1, hcf1, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hcf1' : cf1 = .Continue val1 := by
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1; exact hcf1.symm
        subst hcf1'
        obtain ⟨p3, hp3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hrest3 : p3.steps.val.length = p2.steps.val.length ∧ BeamcProofs.CertCheck.SegprodTrace.Rest p2 p3 := by
          split at hp3
          · obtain ⟨_, -, hp3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp3
            have e3 := Result.ok_injective hp3
            rw [← e3]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
          · have e3 := Result.ok_injective hp3
            rw [← e3]; exact ⟨rfl, .refl _⟩
        have hl3 : p3.steps.val.length = p2.steps.val.length := hrest3.1
        obtain ⟨⟨p4, first1⟩, hp4, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hlm4 := BeamcProofs.CertCheck.SegprodTrace.link_mono hp4
        have hrest4 : BeamcProofs.CertCheck.SegprodTrace.Rest p1 p4 :=
          (BeamcProofs.CertCheck.SegprodTrace.push_step_ext hp2).rest.trans (hrest3.2.trans hlm4.2.2.1)
        obtain ⟨c1', hc1'_eq, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        have hc1'_val : c1' = cc := by
          rw [BeamcProofs.CertCheck.JccSteps.cut_of_congr hrest4.isCut l] at hc1'_eq
          exact Result.ok_injective (hc1'_eq.symm.trans hcc)
        subst hc1'_val
        rw [ite_eq_left (by simp [hne])] at hjcc
        obtain ⟨⟨mf2, hb⟩, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
        cases hb with
        | true =>
          simp only [uncurry_apply_pair, ↓reduceIte] at hjcc
          obtain ⟨i1, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          obtain ⟨v0, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          obtain ⟨⟨r2, p5⟩, hp5, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hp5 with ⟨hr2, rfl⟩ | ⟨val2, hr2, hv2, hp5_s, -⟩
          · obtain ⟨⟨r2', p5'⟩, hp5', hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have e_hp5 := Result.ok_injective (hp5'.symm.trans hp5)
            simp only [Prod.mk.injEq] at e_hp5
            rcases e_hp5 with ⟨rfl, rfl⟩
            rw [hr2] at hjcc
            obtain ⟨cf2, hcf2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have hcf2' : cf2 = .Break (core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE) := by
              simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; exact hcf2.symm
            subst hcf2'
            obtain ⟨r0, hr0, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have hr0_eq : r0 = .Err mach_verify.segprod.ERR_SEGMENT_SIZE := by
              simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr0.symm
            have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
            have herr := hne_err _ (e.1.symm.trans hr0_eq)
            simp [mach_verify.segprod.ERR_SEGMENT_SIZE] at herr
          · rw [hr2] at hjcc
            obtain ⟨cf2, hcf2, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have hcf2' : cf2 = .Continue val2 := by
              simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf2; exact hcf2.symm
            subst hcf2'
            obtain ⟨⟨r3, p6⟩, hp6, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            simp only [uncurry_apply_pair] at hjcc
            cases r3 with
            | Err e3 =>
              obtain ⟨cf3, hcf3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have hcf3' : cf3 = .Break (core.result.Result.Err e3) := by
                simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; exact hcf3.symm
              subst hcf3'
              obtain ⟨r0, hr0, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨er0, hr0_eq⟩ := BeamcProofs.RouteB.E2.residual_err hr0
              have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
              have herr := hne_err _ (e.1.symm.trans hr0_eq)
              have h_ne0 : er0 ≠ 0#u16 := by
                have h_er0 : er0 = e3 := by
                  have h_r : core.result.Result.Err (T := mach_verify.segprod.Op) er0 = core.result.Result.Err e3 := by
                    rw [← hr0_eq]
                    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr0.symm
                  cases h_r; rfl
                rw [h_er0]
                unfold mach_verify.segprod.push_edge at hp6
                obtain ⟨r_off, -, hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp6
                split at hpe
                · have e_f := Result.ok_injective hpe; simp only [Prod.mk.injEq] at e_f
                  have h_r2 : core.result.Result.Err (T := U32) e3 = core.result.Result.Err mach_verify.segprod.ERR_FRAME := e_f.1.symm
                  cases h_r2; simp [mach_verify.segprod.ERR_FRAME]
                · unfold mach_verify.segprod.push_end at hpe
                  obtain ⟨⟨ra, pa⟩, hps, hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe
                  rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hps with ⟨hra, rfl⟩ | ⟨va, hra, -, -, -⟩
                  · obtain ⟨⟨ra', pa'⟩, hps', hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe
                    have ea_ps := Result.ok_injective (hps'.symm.trans hps)
                    simp only [Prod.mk.injEq] at ea_ps
                    rcases ea_ps with ⟨rfl, rfl⟩
                    rw [hra] at hpe
                    obtain ⟨cfa, hcfa, hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe
                    have hcfa' : cfa = .Break (core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE) := by
                      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcfa; exact hcfa.symm
                    subst hcfa'
                    obtain ⟨rb, hrb, hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe
                    have ea := Result.ok_injective hpe; simp only [Prod.mk.injEq] at ea
                    have h_rb' : rb = core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE := by
                      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hrb.symm
                    have h_r2 : core.result.Result.Err (T := U32) e3 = core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE :=
                      ea.1.symm.trans h_rb'
                    cases h_r2; simp [mach_verify.segprod.ERR_SEGMENT_SIZE]
                  · rw [hra] at hpe
                    obtain ⟨cfa, hcfa, hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe
                    have hcfa' : cfa = .Continue va := by
                      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcfa; exact hcfa.symm
                    subst hcfa'
                    obtain ⟨_, -, hpe⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe
                    cases Result.ok_injective hpe
              exact absurd herr h_ne0
            | Ok v3 =>
              obtain ⟨cf3, hcf3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have hcf3' : cf3 = .Continue v3 := by
                simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; exact hcf3.symm
              subst hcf3'
              obtain ⟨hv3, hk6, -, -⟩ := BeamcProofs.CertCheck.JccSteps.edge_push hp6 rfl
              have hkp6 : (BeamcProofs.CertCheck.JccSteps.kinds p6)[p5.steps.val.length]? = some .End := by
                rw [hk6, List.getElem?_append_right (by simp [BeamcProofs.CertCheck.JccSteps.kinds_length])]
                simp [BeamcProofs.CertCheck.JccSteps.kinds_length]
              have hl2 : p2.steps.val.length = p1.steps.val.length + 1 := by
                rw [hp2_s]; simp
              have hl5 : p5.steps.val.length = p4.steps.val.length + 1 := by
                rw [hp5_s]; simp
              have hlp4 := hlm4.2.1
              have hle_idx : p1.steps.val.length ≤ p5.steps.val.length := by omega
              obtain ⟨st_e, hst_e⟩ : ∃ st_e, p6.steps.val[p5.steps.val.length]? = some st_e := by
                rw [List.getElem?_eq_some_iff] at hkp6
                exact ⟨_, List.getElem?_eq_getElem (by simpa [BeamcProofs.CertCheck.JccSteps.kinds_length] using hkp6.1)⟩
              have hke : st_e.kind = .End := by
                simp [BeamcProofs.CertCheck.JccSteps.kinds, hst_e] at hkp6; exact hkp6
              obtain ⟨ic7, hic7, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨⟨st7, imb7⟩, hss7, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨-, himb7⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hss7
              obtain ⟨ic8, hic8, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨⟨st8, imb8⟩, hss8, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨-, himb8⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hss8
              obtain ⟨sk, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨_, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨_, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              obtain ⟨_, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
              have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
              have hi7_val : ic7.val = val2.val := by
                have hic7' := Result.ok_injective hic7; rw [← hic7']
                have hcast := UScalar.cast_val_eq .Usize val2
                have hb2 : val2.val < 2 ^ 32 := val2.hBounds
                rw [hcast]; have hnb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
                rw [hnb]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by omega)
              have hi8_val : ic8.val = val1.val := by
                have hic8' := Result.ok_injective hic8; rw [← hic8']
                have hcast := UScalar.cast_val_eq .Usize val1
                have hb1 : val1.val < 2 ^ 32 := val1.hBounds
                rw [hcast]; have hnb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
                rw [hnb]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨ks_ne, hk_ne, hnotin⟩ := hnoEnd
              have h_kind : p'.steps.val[p5.steps.val.length]? = some st_e := by
                rw [← e.2.1]
                change (imb8 _).val[p5.steps.val.length]? = some st_e
                rw [himb8, List.getElem?_set_ne (by rw [hi8_val, hv1]; omega)]
                change (imb7 _).val[p5.steps.val.length]? = some st_e
                rw [himb7, List.getElem?_set_ne (by rw [hi7_val, hv2]; omega)]
                exact hst_e
              have hmem : opt_verify.seg.StepKind.End ∈ ks_ne := by
                have h1 : (BeamcProofs.CertCheck.JccSteps.kinds p')[p5.steps.val.length]? = some .End := by
                  simp [BeamcProofs.CertCheck.JccSteps.kinds, h_kind, hke]
                rw [hk_ne, List.getElem?_append_right (by simp [BeamcProofs.CertCheck.JccSteps.kinds_length]; omega)] at h1
                exact List.mem_of_getElem? h1
              exact hnotin hmem
        | false =>
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hjcc
          obtain ⟨⟨r3, p6⟩, hp6, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
          simp only [uncurry_apply_pair] at hjcc
          cases r3 with
          | Err e3 =>
            obtain ⟨cf3, hcf3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have hcf3' : cf3 = .Break (core.result.Result.Err e3) := by
              simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; exact hcf3.symm
            subst hcf3'
            obtain ⟨r0, hr0, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨er0, hr0_eq⟩ := BeamcProofs.RouteB.E2.residual_err hr0
            have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
            have herr := hne_err _ (e.1.symm.trans hr0_eq)
            have h_ne0 : er0 ≠ 0#u16 := by
              have h_er0 : er0 = e3 := by
                have h_r : core.result.Result.Err (T := mach_verify.segprod.Op) er0 = core.result.Result.Err e3 := by
                  rw [← hr0_eq]
                  simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr0.symm
                cases h_r; rfl
              rw [h_er0]
              unfold mach_verify.segprod.push_edge at hp6
              obtain ⟨r_off, -, hpe'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp6
              split at hpe'
              · have e_f := Result.ok_injective hpe'; simp only [Prod.mk.injEq] at e_f
                have h_r2 : core.result.Result.Err (T := U32) e3 = core.result.Result.Err mach_verify.segprod.ERR_FRAME := e_f.1.symm
                cases h_r2; simp [mach_verify.segprod.ERR_FRAME]
              · unfold mach_verify.segprod.push_end at hpe'
                obtain ⟨⟨ra, pa⟩, hps, hpe''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe'
                rcases BeamcProofs.CertCheck.SegprodTrace.push_step_ok hps with ⟨hra, rfl⟩ | ⟨va, hra, -, -, -⟩
                · rw [hra] at hpe''
                  obtain ⟨cfa, hcfa, hpe''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe''
                  have hcfa' : cfa = .Break (core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE) := by
                    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcfa; exact hcfa.symm
                  subst hcfa'
                  obtain ⟨rb, hrb, hpe''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe''
                  have ea := Result.ok_injective hpe''; simp only [Prod.mk.injEq] at ea
                  have h_rb' : rb = core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE := by
                    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hrb.symm
                  have h_r2 : core.result.Result.Err (T := U32) e3 = core.result.Result.Err mach_verify.segprod.ERR_SEGMENT_SIZE :=
                    ea.1.symm.trans h_rb'
                  cases h_r2; simp [mach_verify.segprod.ERR_SEGMENT_SIZE]
                · rw [hra] at hpe''
                  obtain ⟨cfa, hcfa, hpe''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe''
                  have hcfa' : cfa = .Continue va := by
                    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcfa; exact hcfa.symm
                  subst hcfa'
                  obtain ⟨_, -, hpe''⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpe''
                  cases Result.ok_injective hpe''
            exact absurd herr h_ne0
          | Ok v3 =>
            obtain ⟨cf3, hcf3, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have hcf3' : cf3 = .Continue v3 := by
              simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; exact hcf3.symm
            subst hcf3'
            obtain ⟨hv3, hk6, -, -⟩ := BeamcProofs.CertCheck.JccSteps.edge_push hp6 rfl
            have hkp6 : (BeamcProofs.CertCheck.JccSteps.kinds p6)[p4.steps.val.length]? = some .End := by
              rw [hk6, List.getElem?_append_right (by simp [BeamcProofs.CertCheck.JccSteps.kinds_length])]
              simp [BeamcProofs.CertCheck.JccSteps.kinds_length]
            obtain ⟨st_e, hst_e⟩ : ∃ st_e, p6.steps.val[p4.steps.val.length]? = some st_e := by
              rw [List.getElem?_eq_some_iff] at hkp6
              exact ⟨_, List.getElem?_eq_getElem (by simpa [BeamcProofs.CertCheck.JccSteps.kinds_length] using hkp6.1)⟩
            have hke : st_e.kind = .End := by
              simp [BeamcProofs.CertCheck.JccSteps.kinds, hst_e] at hkp6; exact hkp6
            obtain ⟨ic, hic, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨⟨ss, imb⟩, hss, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨hlt_ss, himb⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hss
            obtain ⟨sk, hsk, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨_, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨_, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            obtain ⟨_, -, hjcc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hjcc
            have e := Result.ok_injective hjcc; simp only [Prod.mk.injEq] at e
            have hl2 : p2.steps.val.length = p1.steps.val.length + 1 := by
              rw [hp2_s]; simp
            have hlp4 := hlm4.2.1
            have hic_val : ic.val = val1.val := by
              have hic' := Result.ok_injective hic; rw [← hic']
              have hcast := UScalar.cast_val_eq .Usize val1
              have hb1 : val1.val < 2 ^ 32 := val1.hBounds
              rw [hcast]; have hnb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
              rw [hnb]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by omega)
            obtain ⟨ks_ne, hk_ne, hnotin⟩ := hnoEnd
            have h_kind : p'.steps.val[p4.steps.val.length]? = some st_e := by
              rw [← e.2.1]
              change (imb _).val[p4.steps.val.length]? = some st_e
              rw [himb, List.getElem?_set_ne (by rw [hic_val, hv1]; omega)]
              exact hst_e
            have hmem : opt_verify.seg.StepKind.End ∈ ks_ne := by
              have h1 : (BeamcProofs.CertCheck.JccSteps.kinds p')[p4.steps.val.length]? = some .End := by
                simp [BeamcProofs.CertCheck.JccSteps.kinds, h_kind, hke]
              rw [hk_ne, List.getElem?_append_right (by simp [BeamcProofs.CertCheck.JccSteps.kinds_length]; omega)] at h1
              exact List.mem_of_getElem? h1
            exact hnotin hmem

include hg F in
/-- **`EmptyPos` after a macro step** (`StepHop`, `StepW`). -/
theorem emptyPos_macro
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (τ.st k))
    (ep : EmptyPos (P.X g) (P.W g) (CutAt P τ.st) c π i (k, E P τ.st τ.len k)) (same : ∀ j < i, π' j = π j)
    (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
    (np : ¬ InProp P τ.st k')
    (stubB : AtCut P (τ.st k') → ¬ InStub P τ.st k')
    (arm : ∀ pi ci ar0 w0 tr, RunAt (P.X g) c π' i pi ci ar0 w0 tr → ∀ (hs : ci.val < (P.X g).segs.val.length)
      n ch a cl cd t e cond l b, tr[i]? = some (n, ch) → (P.X g).segs.val[ci.val].steps.val[n]? = some a →
        (P.W g).C ci n = some cl → a.kind = .Branch cd t e → cl.op = .Jcc cond l →
        (τ.st k).m.condition cond = some b → b = decide (ch = 0))
    (tail : ∀ ci (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) d y, TailAt (P.W g) cl (τ.st k) d y →
      CallOk (P.W g).p0 cl → (P.W g).C ci y.2.2.1.step.val = some cl →
        y.2.2.1.step.val = cl.pB.steps.val.length + 1 → ¬ AtCut P (τ.st k'))
    (win : ¬ InWindow P τ.st k')
    (stubOp : ∀ m, m < k' → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubBounds.StubLike op)
    (hP : BeamcProofs.RouteB.Checker.MacroWindow.ProducerOf P)
    (back : ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) cond l sb y,
      TgtPc (P.X g) (P.W g) pin ci (τ.st k) y → y.2.2.1.step.val = n → (P.W g).C ci n = some cl →
        n ≠ cl.pB.steps.val.length → (∀ d, ¬ EdgeAt (P.W g) cl (τ.st k) d y) → cl.op = .Jcc cond l →
        mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) →
          AtBack P (τ.st k') sb ∧ StubBack P τ.st k' ∧ ¬ HandlerClobArr P τ.st k' ∧ (τ.st k').func = g) :
    EmptyPos (P.X g) (P.W g) (CutAt P τ.st) c π' (i + 1) (k', 0) := by
  have ncl : ∀ pi ci ar0 w0 tr, RunAt (P.X g) c π' i pi ci ar0 w0 tr → ∀ y ch cl,
      TgtPc (P.X g) (P.W g) pin ci (τ.st k) y → tr[i]? = some (y.2.2.1.step.val, ch) →
        (P.W g).C ci y.2.2.1.step.val = some cl → ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val := by
    intro pi ci ar0 w0 tr hr y ch cl _ hstep hc hCl
    obtain ⟨hcc, hA, ht, hl, hch⟩ := hr
    have hp : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
      ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
    by_cases h0' : E P τ.st τ.len k = 0 ∨ CutAt P τ.st (k, E P τ.st τ.len k)
    · rcases (ep pi ci ar0 w0 tr hp _ ch cl hstep hc).1 h0' with h | h | ⟨-, hcut⟩ | ⟨-, hcut⟩ | h
      · have h0 := h
        subst h0
        obtain ⟨ch0, hch0⟩ := EmptyMoved.armRun_head ht.2.2
        have hstep0 := congrArg Prod.fst (Option.some.inj (hch0.symm.trans hstep))
        obtain ⟨-, -, hj, -⟩ := hCl; omega
      · obtain ⟨-, -, hj, -⟩ := hCl; omega
      · have h1 : E P τ.st τ.len k + 1 = arr P τ.st k := hcut.2
        have hle : arr P τ.st k ≤ E P τ.st τ.len k := by unfold E; exact Nat.le_add_right _ _
        omega
      · have h1 : E P τ.st τ.len k + 2 = arr P τ.st k := hcut.2
        have hle : arr P τ.st k ≤ E P τ.st τ.len k := by unfold E; exact Nat.le_add_right _ _
        omega
      · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hCl
        exact (h.2.1.ne_jcc cond l hop).elim
    · push Not at h0'
      exact absurd hCl ((ep pi ci ar0 w0 tr hp _ ch cl hstep hc).2.2.1 h0'.1 h0'.2).2.2
  have gone : ∀ pi ci ar0 w0 tr, RunAt (P.X g) c π' i pi ci ar0 w0 tr → ∀ y ch,
      TgtPc (P.X g) (P.W g) pin ci (τ.st k) y → tr[i]? = some (y.2.2.1.step.val, ch) → ∀ cl,
        (P.W g).C ci y.2.2.1.step.val = some cl → LeadCall cl →
          y.2.2.1.step.val ≠ cl.pB.steps.val.length := by
    intro pi ci ar0 w0 tr hr y ch hpc hstep cl hc lc
    obtain ⟨hcc, hA, ht, hl, hch⟩ := hr
    exact lead_gone h0 hz thunk T CL hlt hin hB nB R F.func hpc hc lc fun a b =>
      ((ep pi ci ar0 w0 tr ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩ _ ch cl
        hstep hc).2.2.1 a b).1
  have hcl_of_cut2 : ∀ {pi ci ar0 w0 tr}, RunAt (P.X g) c π' i pi ci ar0 w0 tr →
      ∀ (hs : ci.val < (P.X g).segs.val.length) {y ch a cl},
      TgtPc (P.X g) (P.W g) pin ci (τ.st k) y → tr[i]? = some (y.2.2.1.step.val, ch) →
      (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a →
      (P.W g).C ci y.2.2.1.step.val = some cl →
      (∀ l, cl.op ≠ .Label l) →
      CutAt P τ.st (k', 2) →
      ∃ cond l i', cl.op = .Jcc cond l ∧
        mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none ∧
        HandlerClobAt P (movePc (τ.st k) cl.pos.val) ∧
        (movePc (τ.st k) cl.pos.val).m.condition cond = some true ∧
        k' = i' + 1 ∧ τ.st i' = movePc (τ.st k) cl.pos.val := by
    intro pi ci ar0 w0 tr hr hs y ch a cl hpc hstep ha hc nl hc2
    obtain ⟨hcut_k', h2⟩ := hc2
    have hclA_ex : HandlerClobArr P τ.st k' := by
      unfold arr at h2
      by_contra hn
      rw [ite_eq_right fun h => hn h.2.2] at h2
      split at h2 <;> omega
    obtain ⟨i', hi', hclA, htaken, hpr', -⟩ := hclA_ex
    have hf_k := hpc.1.trans F.func
    have hpc0 := hpc
    obtain ⟨-, _, cl1, d, -, I, hc1, pos, -⟩ := hpc0
    rw [hc] at hc1; cases hc1
    have ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) cl.entry := by
      rcases pos with ⟨h, -⟩ | h | h
      · exact h
      · have hr0 := hr
        obtain ⟨-, -, ⟨_, _, r⟩, hl, -⟩ := hr0
        obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hl)
        have nE' : a1.kind ≠ .End := by
          rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
          · exact h2
          · rw [h2]; simp
        rw [ha] at h1; cases h1
        refine (tail ci cl d y h (I.ok _ _ hc) hc ?_ hcut_k'.1).elim
        obtain ⟨-, -, -, a', ha', hk⟩ := tail_steps I hc (tailCall_of_tailRes h.1)
        rw [ha] at ha'; obtain rfl := Option.some.inj ha'
        rcases h.2 with ⟨h', -⟩ | ⟨h', -⟩
        · exact h'
        · rcases hk with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
          · omega
          · omega
          · exact (nE' e).elim
      · rcases h.1 with hE | hCl
        · exfalso
          have hr0 := hr
          obtain ⟨-, -, ⟨_, _, r⟩, hl, -⟩ := hr0
          obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hl)
          have h3 := edge_end (T.inv ci hs) h1 hE hc
          rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
          · exact h2 h3
          · rw [h3] at h2; cases h2
        · exact (ncl pi ci ar0 w0 tr hr y ch cl hpc hstep hc hCl).elim
    obtain ⟨j, hkj, hjk, hsj⟩ := reach_op h0 hz thunk T CL hlt hin R (fun h => notB_of_passed R hlt h hB)
      hf_k nl ha0
    have hfj : (τ.st j).func = g := by rw [hsj]; exact hf_k
    have hpj : (τ.st j).m.pc = cl.pos.val := by rw [hsj]; rfl
    have hopj : opOf P (τ.st j) = some cl.op := call_opAt cl (by rw [hfj]; exact T.code) hpj
    have hpr_j : Produced P (τ.st j) := by
      unfold Produced; rw [hfj]
      exact ⟨hg, ci, hs, _, cl, I.lt hc, hc, hpj.symm, nl⟩
    obtain rfl : j = i' := by
      by_contra hne
      have hlt' : j + 1 < k' := by omega
      have noB : NoTrapRun.NoB P τ.st j (k' - 1) := fun m a b => nB m (by omega) (by omega)
      by_cases hst : InStub P τ.st (j + 1)
      · exfalso
        obtain ⟨i0, sb, hi0, hat, nobk⟩ := NoTrapRun.stub_stays hst (Nat.le_succ j) (by omega) noB
        have hst_i' : InStub P τ.st i' := ⟨i0, sb, by omega, hat, fun m a b => nobk m a (by omega)⟩
        obtain ⟨op, hop_s, hlike⟩ := stubOp i' (by omega) hst_i'
        obtain ⟨cond', l', hop', -⟩ := hclA.1
        rw [hop'] at hop_s; cases hop_s
        exact hlike.1 _ _ rfl
      by_cases hw : InWindow P τ.st (j + 1)
      · obtain ⟨i0, h3, h4, rs, h5⟩ := NoTrapRun.window_stays hw (Nat.le_succ j) (by omega) noB
        rcases Nat.lt_trichotomy (i0 + 4) k' with hlt4 | heq4 | hgt4
        · exact (nB (i0 + 4) (by omega) hlt4 (.inr (.inr (.inl ⟨i0, rs, .inl rfl⟩)))).elim
        · obtain ⟨-, -, -, op, hop_w, hw_cases⟩ :=
            MacroWindow.resolver_at hP (j := i') (hin.le (by omega)) rs (by omega) (by omega)
          exfalso
          obtain ⟨cond', l', hop', -⟩ := hclA.1
          have hi'_eq3 : i' = i0 + 3 := by omega
          have : op = .Jcc cond' l' := by
            rw [hi'_eq3] at hop' hop_w
            exact Option.some.inj (hop_w.symm.trans hop')
          rcases hw_cases with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ⟨_, _, h⟩ | ⟨_, h⟩⟩
          · omega
          · omega
          · rw [this] at h; cases h
          · rw [this] at h; cases h
        · by_cases htail : AtTailResolver P (τ.st i0)
          · by_cases hk3 : k' < i0 + 3
            · exact absurd (⟨i0, by omega, hgt4, rs, fun _ => hk3⟩ : InWindow P τ.st k') win
            · have hi'_eq2 : i' = i0 + 2 := by have := h5 htail; omega
              obtain ⟨-, hfn_i, hpc_i, -⟩ := MacroWindow.resolver_at hP (j := i') (hin.le (by omega)) rs (by omega) (by omega)
              obtain ⟨⟨c', hcal, -⟩, -⟩ := rs.1
              obtain ⟨q0, hq0, -⟩ := htail
              obtain ⟨-, h5_i, q_i, hqi_val, -, hres_i⟩ := hclA
              have hqi_add : q_i.val + 3 = q0.val := by
                rw [hqi_val, hpc_i, hi'_eq2, hq0]
                rw [hpc_i, hi'_eq2, hq0] at h5_i; omega
              obtain ⟨reg, n, hind⟩ := resolver_handler_call_ind3 hres_i
              obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i0).func]? = some ops := by
                cases hf' : P.prog.funcs[(τ.st i0).func]? with
                | some ops => exact ⟨ops, rfl⟩
                | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
              have hmf := hP.ops _ _ hops
              rw [hfn_i, hqi_add] at hind
              simp only [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hops, hmf, hq0] at hcal
              simp only [Bind.bind, Option.bind_some, hind] at hcal
              cases hcal
          · exact absurd (⟨i0, by omega, hgt4, rs, fun ht => (htail ht).elim⟩ : InWindow P τ.st k') win
      by_cases hnh : AtHandlerResolver P (τ.st j) ∧ (τ.st (j + 1)).m.regs P.arch.retReg = 0
      · obtain ⟨⟨c', hcal, hcr⟩, q, hq, hres⟩ := hnh.1
        have hstepj := τ.step j (hin.le (by omega))
        obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal hstepj
        obtain ⟨hres', -, -⟩ := hrow
        rw [hP.next c' hcr] at hres'
        obtain ⟨hpc1, hfn1, -⟩ := hres'
        obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st j).func]? = some ops := by
          cases hf' : P.prog.funcs[(τ.st j).func]? with
          | some ops => exact ⟨ops, rfl⟩
          | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
        have hmf := hP.ops _ _ hops
        subst hmf
        obtain ⟨hcmp, l1, -, -, -, hjcc, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres
        have at_ : ∀ m, P.prog.opAt (τ.st j).func m = (P.W (τ.st j).func).mf.ops.val[m]? := by
          intro m; simp [MachEv.Prog.opAt, hops]
        have ho1 : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc =
            some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := by
          rw [hfn1, hpc1, at_, hq]; exact hcmp
        have hjk1 : j + 1 < k' := by
          by_contra hle; obtain rfl : k' = j + 1 := by omega
          obtain ⟨hkg, e', he', hpce⟩ := hcut_k'.1
          have hfg : (τ.st (j + 1)).func = g := by rw [hfn1, hfj]
          rw [hfg] at he' hpce
          obtain ⟨l', hl'⟩ := (CL e' he').1 (by rw [← hpce, hpc1, hpj]; omega)
          have hlab : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc = some (.Label l') := by
            rw [hfg]; simp [MachEv.Prog.opAt, T.code, hpce]; exact hl'
          rw [ho1] at hlab; cases hlab
        obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (j + 1) (hin.le (by omega)))
        have f2 : (τ.st (j + 2)).func = (τ.st j).func := by rw [e2]; exact hfn1
        have p2 : (τ.st (j + 2)).m.pc = (τ.st j).m.pc + 2 := by
          rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
        have hjcc_op : P.prog.opAt (τ.st (j + 2)).func (τ.st (j + 2)).m.pc = some (.Jcc .Eq l1) := by
          rw [f2, p2, at_, hq]; exact hjcc
        have hhj : HandlerJump P (τ.st (j + 2)) := by
          refine ⟨l1, hjcc_op, ⟨q, c', by rw [p2, hq], by rw [f2, ← hq]; exact hcal, hcr, by rw [f2]; exact hres⟩, ?_⟩
          rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
          rw [hP.cret, hnh.2]; simp
        have hjk2 : j + 2 < k' := by
          by_contra hle; obtain rfl : k' = j + 2 := by omega
          obtain ⟨hkg, e', he', hpce⟩ := hcut_k'.1
          have hfg : (τ.st (j + 2)).func = g := by rw [f2, hfj]
          rw [hfg] at he' hpce
          obtain ⟨l', hl'⟩ := (CL e' he').1 (by rw [← hpce, p2, hpj]; omega)
          have hlab : P.prog.opAt (τ.st (j + 2)).func (τ.st (j + 2)).m.pc = some (.Label l') := by
            rw [hfg]; simp [MachEv.Prog.opAt, T.code, hpce]; exact hl'
          rw [hjcc_op] at hlab; cases hlab
        have hk'3 : k' = j + 3 := by
          rcases Nat.lt_or_ge (j + 3) k' with h | h
          · exact (nB _ (by omega) h (b_of_handler hhj)).elim
          · omega
        have hi'_eq : i' = j + 2 := by omega
        subst hi'_eq
        obtain ⟨-, h5_i, q_i, hqi_val, -, hres_i⟩ := hclA
        have hqi_add : q_i.val + 3 = q.val := by rw [hqi_val, p2, hq]; rw [p2, hq] at h5_i; omega
        obtain ⟨reg, n, hind⟩ := resolver_handler_call_ind3 hres_i
        rw [hqi_add, f2, ← at_, ← hq] at hind
        simp [MachEv.AbiTable.calleeAt, hind] at hcal
      exact (nB _ (by omega) hlt' (b_of_produced hpr_j hst hw hnh)).elim
    have hclA_orig := hclA
    obtain ⟨⟨cond, l, hop', hst0⟩, -⟩ := hclA_orig
    have hop_eq : cl.op = .Jcc cond l := Option.some.inj (hopj.symm.trans hop')
    rw [hfj] at hst0
    have hcd_eq : (movePc (τ.st k) cl.pos.val).m.condition cond = some true := by
      obtain ⟨cond', l', hop'', hcd'⟩ := htaken
      rw [hopj, hop_eq] at hop''
      cases Option.some.inj hop''
      rw [← hsj]; exact hcd'
    exact ⟨cond, l, j, hop_eq, hst0, by rw [← hsj]; exact hclA, hcd_eq, hi', hsj⟩
  refine emptyPos_arrive hI same T.noErr sf gone ?_ ?_ ?_ ?_
  · -- ncl2_edge
    intro pi ci ar0 w0 tr hr hs y ch v a cl hpc hstep ha hc hc' lt hb es hc2
    have hI' := T.inv ci hs
    have nE : ∀ d, ¬ EdgeAt (P.W g) cl (τ.st k) d y := by
      intro d he
      have hr0 := hr
      obtain ⟨-, -, ⟨_, _, r⟩, hl, -⟩ := hr0
      obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hl)
      rcases he.1 with hE | hCl
      · have h3 := edge_end hI' h1 hE hc
        rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
        · exact h2 h3
        · rw [h3] at h2; cases h2
      · exact ncl pi ci ar0 w0 tr hr y ch cl hpc hstep hc hCl
    obtain ⟨-, -, hnh⟩ := edge_atCut h0 hz thunk hg F T CL hlt hin hB nB R hs hpc ha hc hc' lt es
      hb
      (fun cd t e cond l b hk hop => arm pi ci ar0 w0 tr hr hs _ ch a cl cd t e cond l b hstep ha hc hk hop)
      (fun cond l sb hop hst => back ci _ cl cond l sb y hpc rfl hc (gone pi ci ar0 w0 tr hr y ch hpc hstep cl hc
        (.inr (.inr (.inr ⟨cond, l, sb, hop, by
          obtain ⟨-, _, _, _, -, I, -⟩ := hpc
          exact (stub_at_congr (I.ok _ _ hc).pb.2 l).trans hst⟩)))) nE hop hst)
      (ncl pi ci ar0 w0 tr hr y ch cl hpc hstep hc)
    obtain ⟨-, h2⟩ := hc2
    unfold arr at h2
    rw [ite_eq_right fun h => hnh h.2.2] at h2
    split at h2 <;> omega
  · -- edge
    intro pi ci ar0 w0 tr hr hs y ch v a cl hpc hstep ha hc hc' lt es hb
    have hI' : BeamcProofs.CertCheck.SegprodTrace.Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0
        (P.X g).segs.val[ci.val].steps.val (P.W g).arF ((P.W g).C ci) := T.inv ci hs
    have nE : ∀ d, ¬ EdgeAt (P.W g) cl (τ.st k) d y := by
      intro d he
      have hr0 := hr
      obtain ⟨-, -, ⟨_, _, r⟩, hl, -⟩ := hr0
      obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hl)
      rcases he.1 with hE | hCl
      · have h3 := edge_end hI' h1 hE hc
        rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
        · exact h2 h3
        · rw [h3] at h2
          cases h2
      · exact ncl pi ci ar0 w0 tr hr y ch cl hpc hstep hc hCl
    rcases es with es | hCl
    · obtain ⟨hat, harr, hnh⟩ := edge_atCut h0 hz thunk hg F T CL hlt hin hB nB R hs hpc ha hc hc' lt es
        hb
        (fun cd t e cond l b hk hop => arm pi ci ar0 w0 tr hr hs _ ch a cl cd t e cond l b hstep ha hc hk hop)
        (fun cond l sb hop hst => back ci _ cl cond l sb y hpc rfl hc (gone pi ci ar0 w0 tr hr y ch hpc hstep cl hc
          (.inr (.inr (.inr ⟨cond, l, sb, hop, by
            obtain ⟨-, _, _, _, -, I, -⟩ := hpc
            exact (stub_at_congr (I.ok _ _ hc).pb.2 l).trans hst⟩)))) nE hop hst)
        (ncl pi ci ar0 w0 tr hr y ch cl hpc hstep hc)
      exact ⟨fun _ => ⟨⟨hat, stubB hat⟩, (arr_one ⟨hat, stubB hat⟩ np harr hnh).symm⟩,
       fun hCl => by
         obtain ⟨-, -, b, hb, hkb⟩ := es
         obtain ⟨-, -, -, b', _, hb', hkb', -⟩ := hCl
         rw [hb] at hb'; cases hb'; rw [hkb] at hkb'; cases hkb'⟩
    · constructor
      · intro hE
        obtain ⟨-, -, b, hb, hkb⟩ := hE
        obtain ⟨-, -, -, b', _, hb', hkb', -⟩ := hCl
        rw [hb] at hb'; cases hb'; rw [hkb] at hkb'; cases hkb'
      · intro _
        obtain ⟨hd, ⟨cond, l, hop⟩, hj, b, b', hb0, hkb, hb', hkb'⟩ := hCl
        have hltC : cl.pB.steps.val.length < cl.pA.steps.val.length := by
          have := (List.getElem?_eq_some_iff.mp hb0).1; omega
        obtain ⟨o, hst⟩ := jcc_stub cl hop hltC
        have hst0 := (stub_at_congr (hI'.ok _ _ hc).pb.2 l).symm.trans hst
        cases o with
        | some sb =>
          exfalso
          rcases call_shape cl hop with ⟨-, -, h3, -⟩ |
            ⟨-, _, ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨h, -, _, _, _, hks⟩ | ⟨sb', h, -, hks⟩⟩
          · obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨_, rfl | rfl⟩⟩ := h3 ⟨sb, hst⟩ <;>
              (obtain ⟨m, hj1, hm⟩ := kind_at (by omega : cl.pB.steps.val.length ≤ v.val) hb0 k1
               have hm1 : m = 1 := by omega
               subst hm1
               simp [hkb] at hm)
          · rw [hst] at h
            cases Result.ok_injective h
          · obtain ⟨m, hj1, hm⟩ := kind_at (by omega : cl.pB.steps.val.length ≤ v.val) hb0 k1
            have hm1 : m = 1 := by omega
            subst hm1
            obtain ⟨_, _, _, _, rfl⟩ := hks
            simp [hkb] at hm
        | none =>
          obtain ⟨lo_a, -, -, -⟩ := pushed_step hI' (jcc_noStep hop) ha hc
          obtain ⟨cd, t, e, hk⟩ := edge_before hI' hop hst ha hc hc' lt (by omega)
          have hz0 : ch = 0 := (hb cd t e hk).2
          have ha0 : ∃ d, Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) cl.entry := by
            obtain ⟨-, -, cl1, d, -, -, hc1, pos, -⟩ := hpc
            rw [hc] at hc1
            cases hc1
            refine ⟨d, ?_⟩
            rcases pos with ⟨h, -⟩ | h | h
            · exact h
            · obtain ⟨⟨-, h, -⟩, -⟩ := h
              exact (h.ne_jcc _ _ hop).elim
            · exact (nE d h).elim
          obtain ⟨d0, ha0⟩ := ha0
          obtain ⟨-, i', rfl, hsi, hopi, hcd⟩ := branch_at h0 hz thunk hg T CL hlt hin hB nB R (hpc.1.trans F.func) hs hc hop hst0 ha0
            (taken := true) (fun b hb1 => by rw [arm pi ci ar0 w0 tr hr hs _ ch a cl cd t e cond l b hstep ha hc hk hop hb1, hz0]; rfl)
          have hstep' := τ.step i' hin
          have hfi : (τ.st i').func = g := by rw [hsi]; exact hpc.1.trans F.func
          have hf' : (τ.st (i' + 1)).func = g := by
            obtain ⟨q, -, e⟩ := step_jccTaken (by rw [hfi]; exact T.code) hopi hcd hstep'
            rw [e]; exact hfi
          let y' : BeamcProofs.RouteB.Checker.Walk.WState := (y.1, y.2.1, { y.2.2.1 with step := v }, y.2.2.2)
          have hat := (edgeAt_atCut F hg hs hI' hf' (show (P.W g).C ci y'.2.2.1.step.val = some cl from hc')
            (EdgeAtPc.edgeAt_taken_clob F hs hI' (y := y') hc' hop hf' hj hb0 hkb hb' hkb' hstep' hopi hcd hst0)).1
          have hpr : Produced P (τ.st i') := by
            unfold Produced; rw [hfi]
            exact ⟨hg, ci, hs, _, cl, hI'.lt hc, hc, by rw [hsi]; rfl, fun _ h => by rw [hop] at h; cases h⟩
          obtain ⟨_, _, ks, _, _, hl, hk1, -, -⟩ := BeamcProofs.CertCheck.JccSteps.jcc_end cl hop (by omega : cl.pB.steps.val.length ≤ v.val + 1) hb' hkb'
          rcases hl with ⟨-, -, hbk⟩ | ⟨sb', hs', -⟩
          · have hclA : HandlerClobAt P (τ.st i') :=
              (jcc_handler_clob_iff hfi T.code cl hop hst0 (hI'.ok _ _ hc) hk1 hbk hopi
                (by rw [hsi]; rfl)).1.mpr (by
                rcases hbk with ⟨cd0, t0, e0, rfl | rfl⟩
                · obtain ⟨m, hm1, hkm⟩ := kind_at (by omega : cl.pB.steps.val.length ≤ v.val) hb0 hk1
                  have : m = 1 := by omega
                  subst this; simp [hkb] at hkm
                · exact ⟨cd0, t0, e0, rfl⟩)
            exact ⟨⟨hat, stubB hat⟩, (arr_handler_clob ⟨hat, stubB hat⟩ np hclA ⟨cond, l, hopi, hcd⟩ hpr
              (frames_le_step hstep' (by rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases hopi.symm.trans h))).symm⟩
          · rw [hst] at hs'; cases Result.ok_injective hs'
  · -- ncl2_new
    intro pi ci ar0 w0 tr hr hs y ch ch' v a cl cl' hpc hstep hnext ha hc hc' lt h_first hc2
    have hI' := T.inv ci hs
    have nl : ∀ l, cl.op ≠ .Label l := by
      intro l hlab
      have hr0 := hr
      obtain ⟨-, -, ⟨_, _, r⟩, hl, -⟩ := hr0
      obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hl)
      have h3 := label_end hI' h1 hlab hc
      rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
      · exact h2 h3
      · rw [h3] at h2; cases h2
    obtain ⟨cond, l, i', hop, hst0, hclA, hcd_cl, hi', hsi'⟩ := hcl_of_cut2 hr hs hpc hstep ha hc nl hc2
    have hr0 := hr
    obtain ⟨-, -, ⟨_, _, r⟩, hlt_tr, -⟩ := hr0
    obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hlt_tr)
    have hne_end : a1.kind ≠ .End := by
      rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
      · exact h2
      · rw [h2]; simp
    have hstep_cl : (P.W g).C ci v.val = some cl := by
      have hcl_len : cl.pB.steps.val.length < cl.pA.steps.val.length := by
        obtain ⟨lo, b, hb, -⟩ := pushed_step hI' (jcc_noStep hop) ha hc
        exact Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1
      have hst_cl := (stub_at_congr (hI'.ok _ _ hc).pb.2 l).trans hst0
      have h_no_stub : ∀ sb, mach_verify.segprod.stub_at cl.pB (P.W g).mf l ≠ ok (some sb) := fun sb h => by
        rw [hst_cl] at h; cases Result.ok_injective h
      rcases call_shape cl hop with ⟨h_noEnd, -, -, h4⟩ |
        ⟨hdone, _, ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, _, _, _, hks⟩ | ⟨sb', h, -⟩⟩
      · obtain ⟨ks, k1, h⟩ := h4 hst_cl
        have hlen := congrArg List.length k1
        simp only [kinds, List.length_map, List.length_append] at hlen
        obtain ⟨lo, b, hb, same⟩ := pushed_step hI' (jcc_noStep hop) ha hc
        obtain ⟨m, hm, hkm⟩ := kind_at lo hb k1
        rcases h with rfl | ⟨_, _, _, rfl⟩ | ⟨err, _, _, _, hr_err, hne_err, rfl⟩
        · simp only [List.length_nil, Nat.add_zero] at hlen; omega
        · simp only [List.length_cons, List.length_nil] at hlen
          have hlt_hb := (List.getElem?_eq_some_iff.mp hb).1
          have hm0 : m = 0 := by omega
          subst hm0; simp at hkm
          have h_no_cut : ∃ cc, mach_verify.segprod.cut_of (P.W g).p0 l = ok cc ∧ cc ≠ opt_verify.seg.NONE := by
            have hfj : (movePc (τ.st k) cl.pos.val).func = g := hpc.1.trans F.func
            have hop_j : opOf P (movePc (τ.st k) cl.pos.val) = some (.Jcc cond l) := by
              rw [← hop]; exact call_opAt cl (by rw [hfj]; exact T.code) rfl
            obtain ⟨q, hql, e⟩ := step_jccTaken (by rw [hfj]; exact T.code) hop_j hcd_cl
              (by rw [← hsi']; exact τ.step i' (by rw [← hi']; exact hin))
            obtain ⟨hkg, e', he', hpce⟩ := hc2.1.1
            have hfg' : (τ.st k').func = g := by rw [hi', e]; exact hfj
            rw [hfg'] at he' hpce
            have hpc_k' : (τ.st k').m.pc = q := by rw [hi', e]; rfl
            exact (CL e' he').2 l (by rw [hpce.symm.trans hpc_k']; exact hql)
          obtain ⟨cc, hcc, hne_cc⟩ := h_no_cut
          have h_jcc_ok := cl.eq
          rw [hop] at h_jcc_ok
          exact False.elim (jcc_cut_ne_noEnd h_jcc_ok hst_cl
            (by rw [BeamcProofs.CertCheck.JccSteps.cut_of_congr (hI'.ok _ _ hc).pb.2.isCut l]; exact hcc)
            hne_cc (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
            (fun err hr_err => T.noErr ci hs y.2.2.1.step.val cl err hc hr_err) h_noEnd)
        · exact absurd (T.noErr ci hs y.2.2.1.step.val cl err hc hr_err) hne_err
      · obtain ⟨lo, b, hb, same⟩ := pushed_step hI' (jcc_noStep hop) ha hc
        obtain ⟨m, hm, hkm⟩ := kind_at lo hb k1
        have hpc_j : (movePc (τ.st k) cl.pos.val).m.pc = cl.pos.val := rfl
        have hfn_j : (movePc (τ.st k) cl.pos.val).func = g := hpc.1.trans F.func
        have hop_j : opOf P (movePc (τ.st k) cl.pos.val) = some (.Jcc cond l) := by
          rw [← hop]; exact call_opAt cl (by rw [hfn_j]; exact T.code) hpc_j
        rcases hks with rfl | rfl
        · simp only [List.cons_append, List.nil_append] at k1
          have := (jcc_handler_clob_iff hfn_j T.code cl hop hst0 (hI'.ok _ _ hc) k1 ⟨_, _, _, .inl rfl⟩ hop_j hpc_j).1.mp hclA
          rcases this with ⟨_, _, _, h⟩; cases h
        · have hlen_tot : cl.pA.steps.val.length = cl.pB.steps.val.length + 3 := by
            have := congrArg List.length k1
            simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at this; omega
          have hlt_hb := (List.getElem?_eq_some_iff.mp hb).1
          have hm0 : m = 0 := by
            have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
            rcases hcases with rfl | rfl | rfl
            · rfl
            · simp at hkm
              have hcl_s : HandlerClobStep (P.W g) cl y.2.2.1.step.val := by
                obtain ⟨b1, hb1⟩ : ∃ b1, cl.pA.steps.val[y.2.2.1.step.val + 1]? = some b1 :=
                  ⟨_, List.getElem?_eq_getElem (by omega)⟩
                obtain ⟨m1, hm1, hkm1⟩ := kind_at (by omega : cl.pB.steps.val.length ≤ y.2.2.1.step.val + 1) hb1 k1
                have hm1_2 : m1 = 2 := by omega
                subst hm1_2
                have hke : b1.kind = .End := by
                  rw [List.getElem?_append_right (by simp)] at hkm1
                  simp only [List.length_cons, List.length_nil] at hkm1
                  exact Option.some.inj hkm1.symm
                exact ⟨hdone, ⟨cond, l, hop⟩, by omega, b, b1, hb, hkm.symm, hb1, hke⟩
              exact (ncl pi ci ar0 w0 tr hr y ch cl hpc hstep hc hcl_s).elim
            · exfalso
              rw [List.getElem?_append_right (by simp)] at hkm
              simp only [List.length_cons, List.length_nil] at hkm
              have hb_end : b.kind = .End := Option.some.inj hkm.symm
              rw [ha] at h1; cases h1
              exact hne_end (kind_of_skel (by have hs := same.1; rw [hb_end] at hs; exact hs) fun _ _ _ e => by cases e)
          subst hm0; simp at hkm
          have hvt : v.val = cl.pB.steps.val.length + 1 := by
            have ht0 := (jcc_handler_clob_iff hfn_j T.code cl hop hst0 (hI'.ok _ _ hc) k1 ⟨_, _, _, .inr rfl⟩ hop_j hpc_j).2 _ _ _ rfl
            rcases h2 with ⟨h2_ne, h2_nb, -⟩ | ⟨cd, t, e, hk_br, hbr⟩
            · rw [ha] at h1; cases h1
              have hs := same.1
              rw [← hkm] at hs
              cases hak : a.kind <;> rw [hak] at hs <;> first | exact (h2_nb _ _ _ hak).elim | cases hs
            · rw [ha] at h1; cases h1
              have hch0 : ch = 0 := by
                have hdec := arm pi ci ar0 w0 tr hr hs _ ch a cl cd t e cond l true hstep ha hc hk_br hop hcd_cl
                cases ch with
                | zero => rfl
                | succ n => simp at hdec
              have hbr_t : v.val = t.val := by
                have hv_tr : (tr.get ⟨i + 1, hlt_tr⟩).1 = v.val := by
                  have h1' := List.getElem?_eq_getElem hlt_tr
                  rw [hnext] at h1'
                  exact congrArg Prod.fst (Option.some.inj h1'.symm)
                rw [hv_tr] at hbr
                rw [hch0] at hbr; simpa using hbr
              have ht_ne : t ≠ opt_verify.seg.NONE := by
                have hlt_v := hI'.lt hc'
                have hcap := hI'.cap
                intro h0; rw [h0] at hbr_t; omega
              rcases hI'.arm_keep _ _ _ _ _ _ _ cd t e ha hc hb hkm.symm hk_br ht_ne with h | ⟨htn, _⟩
              · rw [hbr_t, h, ht0]
              · have hlt_v := hI'.lt hc'
                have hcap := hI'.cap
                rw [htn] at ht0
                omega
          have h_cl_v := hI'.span y.2.2.1.step.val cl hc lo (by omega) v.val (by omega) (by omega)
          rw [h_cl_v] at hc'; cases hc'
          exact absurd h_first (by omega)
      · rw [hst_cl] at h; cases Result.ok_injective h
    obtain ⟨lo, -, -, -⟩ := pushed_step hI' (jcc_noStep hop) ha hc
    exact absurd h_first (by rw [hstep_cl] at hc'; cases hc'; omega)
  · -- ncl2_other
    intro pi ci ar0 w0 tr hr hs y ch v cl hpc hstep hc hc' lt h_other hc2
    have hI' := T.inv ci hs
    have ha_ex : ∃ a, (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a :=
      ⟨_, List.getElem?_eq_getElem (hI'.lt hc)⟩
    obtain ⟨a, ha⟩ := ha_ex
    have nl : ∀ l, cl.op ≠ .Label l := by
      intro l hlab
      have hr0 := hr
      obtain ⟨-, -, ⟨_, _, r⟩, hl, -⟩ := hr0
      obtain ⟨a1, h1, h2⟩ := armRun_succ r hstep (List.getElem?_eq_getElem hl)
      have h3 := label_end hI' h1 hlab hc
      rcases h2 with ⟨h2, -⟩ | ⟨_, _, _, h2, -⟩
      · exact h2 h3
      · rw [h3] at h2; cases h2
    obtain ⟨cond, l, i', hop, hst0, hclA, hcd_cl, hi', hsi'⟩ := hcl_of_cut2 hr hs hpc hstep ha hc nl hc2
    rcases h_other with hT | ⟨-, ne, nCl⟩
    · exact absurd hop (fun h => hT.2.1.ne_jcc cond l h)
    · have hst_cl := (stub_at_congr (hI'.ok _ _ hc).pb.2 l).trans hst0
      have hltC : cl.pB.steps.val.length < cl.pA.steps.val.length := by
        obtain ⟨lo, b, hb, -⟩ := pushed_step hI' (jcc_noStep hop) ha hc
        exact Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1
      rcases call_shape cl hop with ⟨h_noEnd, -, -, h4⟩ |
        ⟨hdone, _, ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨-, -, _, _, _, hks⟩ | ⟨sb', h, -⟩⟩
      · obtain ⟨ks, k1, h⟩ := h4 hst_cl
        obtain ⟨lo_a, b_a, hb_a, -⟩ := pushed_step hI' (jcc_noStep hop) ha hc
        obtain ⟨lo_v, b_v, hb_v, -⟩ := pushed_step hI' (jcc_noStep hop) (List.getElem?_eq_getElem (hI'.lt hc')) hc'
        have hlen := congrArg List.length k1
        simp only [kinds, List.length_map, List.length_append] at hlen
        have hb_v_lt : v.val < cl.pA.steps.val.length := (List.getElem?_eq_some_iff.mp hb_v).1
        rcases h with rfl | ⟨_, _, _, rfl⟩ | ⟨err, _, _, _, hr_err, hne_err, rfl⟩
        · simp only [List.length_nil] at hlen; omega
        · simp only [List.length_cons, List.length_nil] at hlen; omega
        · exact absurd (T.noErr ci hs y.2.2.1.step.val cl err hc hr_err) hne_err
      · obtain ⟨lo_a, b_a, hb_a, -⟩ := pushed_step hI' (jcc_noStep hop) ha hc
        obtain ⟨lo_v, b_v, hb_v, -⟩ := pushed_step hI' (jcc_noStep hop) (List.getElem?_eq_getElem (hI'.lt hc')) hc'
        obtain ⟨m_v, hm_v, hkm_v⟩ := kind_at lo_v hb_v k1
        rcases hks with rfl | rfl
        · have hlen_tot : cl.pA.steps.val.length = cl.pB.steps.val.length + 2 := by
            have := congrArg List.length k1
            simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at this; omega
          have hm_eq : m_v = 1 := by
            have hlt_a : v.val < cl.pA.steps.val.length := (List.getElem?_eq_some_iff.mp hb_v).1
            omega
          subst hm_eq; simp at hkm_v
          exact ne ⟨hdone, ⟨cond, l, hop⟩, b_v, hb_v, hkm_v.symm⟩
        · have hlen_tot : cl.pA.steps.val.length = cl.pB.steps.val.length + 3 := by
            have := congrArg List.length k1
            simp only [kinds, List.length_map, List.length_append, List.length_cons, List.length_nil] at this; omega
          have hlt_a : v.val < cl.pA.steps.val.length := (List.getElem?_eq_some_iff.mp hb_v).1
          by_cases hm1 : m_v = 1
          · subst hm1; simp at hkm_v
            obtain ⟨b_e, hb_e⟩ : ∃ b_e, cl.pA.steps.val[v.val + 1]? = some b_e :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            obtain ⟨m_e, hm_e, hkm_e⟩ := kind_at (by omega) hb_e k1
            have hm_e2 : m_e = 2 := by omega
            subst hm_e2
            have hke : b_e.kind = .End := by
              rw [List.getElem?_append_right (by simp)] at hkm_e
              simp only [List.length_cons, List.length_nil] at hkm_e
              exact Option.some.inj hkm_e.symm
            exact nCl ⟨hdone, ⟨cond, l, hop⟩, by omega, b_v, b_e, hb_v, hkm_v.symm, hb_e, hke⟩
          · have hm_eq : m_v = 2 := by omega
            subst hm_eq; simp at hkm_v
            exact ne ⟨hdone, ⟨cond, l, hop⟩, b_v, hb_v, hkm_v.symm⟩
      · rw [hst_cl] at h; cases Result.ok_injective h

include hg F in
/-- **A path that goes on over a macro step is at no cut point**: the step it made to one, no `End`, leaves its
`End Edge` as an empty step there, so the cut point is `(k', 1)`. `fr`: no callee was entered (its entry is a cut point,
`(k', 0)`). Named premises: `np` (UNW-BOUNDARY), `win` (a cut's `Label` is none of a resolver's ops) and `tail`
(a tail resolver's `FrameExit` comes to its `TailJmpInd`, `TailCut.tail_notCut`). -/
theorem notCut_macro
    (hP : BeamcProofs.RouteB.Checker.MacroWindow.ProducerOf P)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (τ.st k))
    (ep : EmptyPos (P.X g) (P.W g) (CutAt P τ.st) c π i (k, E P τ.st τ.len k))
    (same : ∀ j < i, π' j = π j) {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
    (fr : (τ.st k').frames.length ≤ (τ.st k).frames.length) (np : ¬ InProp P τ.st k') (win : ¬ InWindow P τ.st k')
    (tail : ∀ ci (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) d y, TailAt (P.W g) cl (τ.st k) d y →
      CallOk (P.W g).p0 cl → (P.W g).C ci y.2.2.1.step.val = some cl →
        y.2.2.1.step.val = cl.pB.steps.val.length + 1 → ¬ AtCut P (τ.st k')) : ¬ CutAt P τ.st (k', 0) := by
  rintro ⟨hcut, h1⟩
  have na : ¬ Arrived P τ.st k' := fun h => by
    have h2 : 0 < arr P τ.st k' := arr_pos hcut np h
    rw [← h1] at h2
    omega
  obtain ⟨hcc, hA, ht, hl, hch⟩ := hr
  have ht0 := ht
  obtain ⟨y, ch, hpc, hstep⟩ := at_inv hI (⟨hcc, hA, ht, by omega,
    fun j hj => (hch j (by omega)).trans (same j hj)⟩ : InvPath (P.X g) c π i pi ci ar0 w0 tr)
  have hpc' := hpc
  obtain ⟨hf, hs, cl, d, -, I, hc, pos, -⟩ := hpc'
  have hf0 := hf.trans F.func
  obtain ⟨_, _, r⟩ := ht
  obtain ⟨⟨n', ch'⟩, h'⟩ : ∃ q, tr[i + 1]? = some q := ⟨_, List.getElem?_eq_getElem hl⟩
  obtain ⟨a, ha, h2⟩ := armRun_succ r hstep h'
  have nE : a.kind ≠ .End := by
    rcases h2 with ⟨h2, -⟩ | ⟨cd, t, e, hk, -⟩
    · exact h2
    · rw [hk]; simp
  have nl : ∀ l, cl.op ≠ .Label l := fun l h => nE (label_end I ha h hc)
  have nj := fun h => nE (jump_end I (T.noErr ci hs) ha hc h)
  have ha0 : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((τ.st k).m.pc, d) cl.entry := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact h
    · -- a tail resolver's `Float`: its `End Return` ends the path
      refine (tail ci cl d y h (I.ok _ _ hc) hc ?_ hcut.1).elim
      obtain ⟨-, -, -, a', ha', hk⟩ :=
        tail_steps I hc (tailCall_of_tailRes h.1)
      rw [ha] at ha'
      obtain rfl := Option.some.inj ha'
      rcases h.2 with ⟨h', -⟩ | ⟨h', -⟩
      · exact h'
      · rcases hk with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
        · omega
        · omega
        · exact (nE e).elim
    · rcases h.1 with hE | hCl
      · exact (nE (edge_end I ha hE hc)).elim
      · exfalso
        have hp' : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
          ⟨hcc, hA, ht0, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
        by_cases h0' : E P τ.st τ.len k = 0 ∨ CutAt P τ.st (k, E P τ.st τ.len k)
        · rcases (ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).1 h0' with h | h | ⟨-, hcut'⟩ | ⟨-, hcut'⟩ | h
          · have h0 := h
            subst h0
            obtain ⟨ch0, hch0⟩ := EmptyMoved.armRun_head ht0.2.2
            have hstep0 := congrArg Prod.fst (Option.some.inj (hch0.symm.trans hstep))
            obtain ⟨-, -, hj, -⟩ := hCl; omega
          · obtain ⟨-, -, hj, -⟩ := hCl; omega
          · have h1 : E P τ.st τ.len k + 1 = arr P τ.st k := hcut'.2
            have hle : arr P τ.st k ≤ E P τ.st τ.len k := by unfold E; exact Nat.le_add_right _ _
            omega
          · have h1 : E P τ.st τ.len k + 2 = arr P τ.st k := hcut'.2
            have hle : arr P τ.st k ≤ E P τ.st τ.len k := by unfold E; exact Nat.le_add_right _ _
            omega
          · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hCl
            exact (h.2.1.ne_jcc cond l hop).elim
        · push Not at h0'
          exact absurd hCl ((ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).2.2.1 h0'.1 h0'.2).2.2
  obtain ⟨j, hkj, hjk, hsj⟩ := reach_op h0 hz thunk T CL hlt hin R (fun h => notB_of_passed R hlt h hB) hf0 nl ha0
  have hfj : (τ.st j).func = g := by rw [hsj]; exact hf0
  have hpj : (τ.st j).m.pc = cl.pos.val := by rw [hsj]; rfl
  have hopj : opOf P (τ.st j) = some cl.op := call_opAt cl (by rw [hfj]; exact T.code) hpj
  have hpr : Produced P (τ.st j) := by
    unfold Produced
    rw [hfj]
    exact ⟨hg, ci, hs, _, cl, I.lt hc, hc, hpj.symm, nl⟩
  -- the positions between are no boundary
  have no : NoTrapRun.NoB P τ.st j (k' - 1) := fun m a b => nB m (by omega) (by omega)
  by_cases hst : InStub P τ.st (j + 1)
  · -- back from the cold stub
    have hne : j + 1 ≠ k' := fun h => hcut.2 (h ▸ hst)
    obtain ⟨i0, sb, hi0, hat, nobk⟩ := NoTrapRun.stub_stays hst (Nat.le_succ j) (show j + 1 ≤ k' - 1 by omega) no
    have hb : AtBack P (τ.st k') sb := by
      by_contra hb
      refine hcut.2 ⟨i0, sb, by omega, hat, fun m a b => ?_⟩
      rcases Nat.lt_or_eq_of_le b with h | rfl
      · exact nobk m a (by omega)
      · exact hb
    exact na (.inl ⟨i0, sb, by omega, hat, hb, fun m a b => nobk m a (by omega)⟩)
  by_cases hw : InWindow P τ.st (j + 1)
  · -- past a resolver's call
    have hne : j + 1 ≠ k' := fun h => win (h ▸ hw)
    obtain ⟨i0, h3, h4, rs, h5⟩ := NoTrapRun.window_stays hw (Nat.le_succ j) (show j + 1 ≤ k' - 1 by omega) no
    refine na (.inr (.inl ⟨⟨i0, rs, ?_⟩, j, hjk, ?_, by rw [hsj]; exact fr⟩))
    swap
    · obtain ⟨i1, h6, h7, rs1, -⟩ := hw
      by_contra h
      exact nB (i1 + 4) (by omega) (by omega) (.inr (.inr (.inl ⟨i1, rs1, .inl rfl⟩)))
    by_contra hx
    refine win ⟨i0, by omega, ?_, rs, fun ht => ?_⟩
    · by_contra h
      exact hx (.inl (by omega))
    · have := h5 ht
      by_contra h
      exact hx (.inr ⟨by omega, ht⟩)
  -- just past the op
  by_cases hnh : AtHandlerResolver P (τ.st j) ∧ (τ.st (j + 1)).m.regs P.arch.retReg = 0
  · obtain ⟨⟨c', hcal, hcr⟩, q, hq, hres⟩ := hnh.1
    have hstepj := τ.step j (hin.le (by omega))
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal hstepj
    obtain ⟨hres', -, -⟩ := hrow
    rw [hP.next c' hcr] at hres'
    obtain ⟨hpc1, hfn1, -⟩ := hres'
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st j).func]? = some ops := by
      cases hf' : P.prog.funcs[(τ.st j).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
    have hmf := hP.ops _ _ hops
    subst hmf
    obtain ⟨hcmp, l1, -, -, -, hjcc, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres
    have at_ : ∀ m, P.prog.opAt (τ.st j).func m = (P.W (τ.st j).func).mf.ops.val[m]? := by
      intro m; simp [MachEv.Prog.opAt, hops]
    have ho1 : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc =
        some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := by
      rw [hfn1, hpc1, at_, hq]; exact hcmp
    have hjk1 : j + 1 < k' := by
      by_contra hle
      obtain rfl : k' = j + 1 := by omega
      obtain ⟨hkg, e', he', hpce⟩ := hcut.1
      have hfg : (τ.st (j + 1)).func = g := by rw [hfn1, hfj]
      rw [hfg] at he' hpce
      obtain ⟨l', hl'⟩ := (CL e' he').1 (by rw [← hpce, hpc1, hpj]; omega)
      have hlab : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc = some (.Label l') := by
        rw [hfg]; simp [MachEv.Prog.opAt, T.code, hpce]; exact hl'
      rw [ho1] at hlab; cases hlab
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (j + 1) (hin.le (by omega)))
    have f2 : (τ.st (j + 2)).func = (τ.st j).func := by rw [e2]; exact hfn1
    have p2 : (τ.st (j + 2)).m.pc = (τ.st j).m.pc + 2 := by
      rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
    have hjcc_op : P.prog.opAt (τ.st (j + 2)).func (τ.st (j + 2)).m.pc = some (.Jcc .Eq l1) := by
      rw [f2, p2, at_, hq]; exact hjcc
    have hhj : HandlerJump P (τ.st (j + 2)) := by
      refine ⟨l1, hjcc_op, ⟨q, c', by rw [p2, hq], by rw [f2, ← hq]; exact hcal, hcr, by rw [f2]; exact hres⟩, ?_⟩
      rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
      rw [hP.cret, hnh.2]; simp
    have hjk2 : j + 2 < k' := by
      by_contra hle
      obtain rfl : k' = j + 2 := by omega
      obtain ⟨hkg, e', he', hpce⟩ := hcut.1
      have hfg : (τ.st (j + 2)).func = g := by rw [f2, hfj]
      rw [hfg] at he' hpce
      obtain ⟨l', hl'⟩ := (CL e' he').1 (by rw [← hpce, p2, hpj]; omega)
      have hlab : P.prog.opAt (τ.st (j + 2)).func (τ.st (j + 2)).m.pc = some (.Label l') := by
        rw [hfg]; simp [MachEv.Prog.opAt, T.code, hpce]; exact hl'
      rw [hjcc_op] at hlab; cases hlab
    have hk'3 : k' = j + 3 := by
      rcases Nat.lt_or_ge (j + 3) k' with h | h
      · exact (nB _ (by omega) h (b_of_handler hhj)).elim
      · omega
    have hfl : (τ.st (j + 3)).frames.length ≤ (τ.st (j + 2)).frames.length := by
      have hst2 := τ.step (j + 2) (hin.le (by omega))
      obtain ⟨_, -, -, hcond⟩ := hhj
      obtain ⟨q', -, hmv⟩ := BeamcProofs.RouteB.Checker.BranchHopOf.step_jccTaken
        (by rw [f2]; exact hops) hjcc_op hcond hst2
      rw [hmv]
    rw [hk'3] at na
    exact na (.inr (.inr (.inr (.inr ⟨j + 2, by omega, hhj, hfl⟩))))
  have hk' : k' = j + 1 := by
    rcases Nat.lt_or_ge (j + 1) k' with h | h
    · exact (nB _ (by omega) h (b_of_produced hpr hst hw hnh)).elim
    · omega
  subst hk'
  refine na (.inr (.inr (.inl ⟨j, rfl, hpr, fun l h => ?_, fun g' h => ?_, fun r h => ?_, ?_⟩)))
  · exact nj (.inl ⟨l, Option.some.inj (hopj.symm.trans h)⟩)
  · exact nj (.inr (.inl ⟨g', Option.some.inj (hopj.symm.trans h)⟩))
  · exact nj (.inr (.inr ⟨r, Option.some.inj (hopj.symm.trans h)⟩))
  · rw [hsj]
    exact fr

omit h0 hz thunk T CL hlt hin hB nB R in
/-- **Where a callee returned before a cut's `Label` the path is at no cut point yet.** -/
theorem notCut_ret {i : Nat} (he : AtEnd P (τ.st i)) (hf : (τ.st (i + 1)).frames.length < (τ.st i).frames.length)
    (np : ¬ InProp P τ.st (i + 1)) : ¬ CutAt P τ.st (i + 1, 0) := by
  rintro ⟨hc, h⟩
  have h2 : 0 < arr P τ.st (i + 1) := arr_ret_pos hc np he hf
  rw [← h] at h2
  omega

end Run

end BeamcProofs.RouteB.Checker.EmptyArrive
