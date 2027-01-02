import BeamcProofs.CertCheck.SegprodInner
import BeamcProofs.RouteB.Checker.EmptyArm
import BeamcProofs.RouteB.Checker.EventTgt

/-!
# A walk that stays in a call (EMPTY-STEPS; LV)

Two steps of one call, the first no `End` (`inner_next`): the packed resolver's tail call's (`TailRes`), a `Jcc`'s
`End Edge` second (`EdgeStep`), or an empty step first (`LeadCall`), the call's first step. `armRun_succ` gives the
steps a path visits one after another, and `next_step` puts the two together: the next step of a path is another call's
first, or one of these.
-/

namespace BeamcProofs.RouteB.Checker.EmptyInner

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.JccSteps
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.BranchHopOf (jcc_stub)
open BeamcProofs.RouteB.Checker.EmptyMoved
open BeamcProofs.RouteB.Checker.EventTgt (kind_at rt_answer tailRes_of)

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep}
  (I : Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) {c : Call W.mf W.sigs W.atoms}
include I

/-- A step of a call that hands back no step is one the call pushed. -/
theorem pushed_step (nst : ∀ k ws, c.r ≠ .Ok (.Step k ws)) {j : Nat} {x : SymStep} (hx : steps[j]? = some x)
    (hc : W.C ci j = some c) :
    c.pB.steps.val.length ≤ j ∧ ∃ b, c.pA.steps.val[j]? = some b ∧ Same b x := by
  obtain ⟨c1, h1, o, -⟩ := I.get j x hx
  rw [hc] at h1
  cases h1
  cases o with
  | stepped h _ _ _ => exact absurd h (nst _ _)
  | inCall lo hb same _ => exact ⟨lo, _, hb, same⟩

/-- **Of two steps of a `Jcc`**, the first no `End`: the second is its `End Edge` (or its `handler_jcc`
`Float` clobber right before it), or the first its stub's `Float`. -/
theorem inner_jcc (ne : NoErr (W.C ci)) {cond : beamc_core.mach.Cond} {l : U32} (hop : c.op = .Jcc cond l) {j j' : Nat} {a : SymStep}
    (ha : steps[j]? = some a) (hk : a.kind ≠ .End) (hc : W.C ci j = some c) (hc' : W.C ci j' = some c) (hlt : j < j') :
    EdgeStep W c j' ∨ HandlerClobStep W c j' ∨ (LeadCall c ∧ j = c.pB.steps.val.length) := by
  have ha' := List.getElem?_eq_getElem (I.lt hc')
  have sh := call_shape c hop
  have nst : ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
    rcases sh with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · intro k ws e
      rw [h] at e
      cases e
  obtain ⟨lo, b, hb, same⟩ := pushed_step I nst ha hc
  obtain ⟨lo', b', hb', same'⟩ := pushed_step I nst ha' hc'
  have hkb : b.kind ≠ .End := by
    intro h
    have h1 := same.1
    rw [h] at h1
    exact hk (kind_of_skel h1 fun _ _ _ e => by cases e)
  -- the second step is the `End` when its kind is
  have edge : b'.kind = .End → EdgeStep W c j' := fun h => by
    have h1 := same'.1
    rw [h] at h1
    exact edgeStep_of I ha' (kind_of_skel h1 fun _ _ _ e => by cases e) hc' hop
  obtain ⟨o, ho⟩ := jcc_stub c hop (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
  rcases sh with ⟨-, -, h3, h4⟩ | ⟨hr, l', ks, ⟨e, v, ⟨k1, -⟩, -⟩, hl⟩
  · cases o with
    | none =>
      exfalso
      obtain ⟨ks, k1, rfl | ⟨x, t, e, rfl⟩ | ⟨err, x, t, e, herr, hne, rfl⟩⟩ := h4 ho
      · obtain ⟨m, -, hm⟩ := kind_at lo hb k1
        simp at hm
      · obtain ⟨m', hj', hm'⟩ := kind_at lo' hb' k1
        have := (List.getElem?_eq_some_iff.mp hm').1
        simp at this
        omega
      · exact hne (ne _ _ _ hc herr)
    | some sb =>
      refine .inr (.inr ⟨.inr (.inr (.inr ⟨cond, l, sb, hop, ho⟩)), ?_⟩)
      obtain ⟨ks, k1, h⟩ := h3 ⟨sb, ho⟩
      obtain ⟨m', hj', hm'⟩ := kind_at lo' hb' k1
      have := (List.getElem?_eq_some_iff.mp hm').1
      have hl : ks.length ≤ 2 := by
        rcases h with ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩ <;> simp
      omega
  · have key : ∀ {n}, ks.length = n → ∃ m m', j = c.pB.steps.val.length + m ∧ j' = c.pB.steps.val.length + m' ∧
        m < n ∧ m' ≤ n ∧ (m' = n → b'.kind = .End) := by
      rintro n rfl
      obtain ⟨m, hj, hm⟩ := kind_at lo hb k1
      obtain ⟨m', hj', hm'⟩ := kind_at lo' hb' k1
      have h2 := (List.getElem?_eq_some_iff.mp hm').1
      simp only [List.length_append, List.length_cons, List.length_nil] at h2
      refine ⟨m, m', hj, hj', by omega, by omega, fun h => ?_⟩
      subst h
      rw [List.getElem?_append_right (le_refl _)] at hm'
      simpa using hm'.symm
    rcases hl with ⟨-, -, x, t, e', rfl | rfl⟩ | ⟨sb, hsb, -, _, _, _, _, rfl⟩
    · obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := key rfl
      simp only [List.length_cons, List.length_nil] at h3 h4 h5
      exact .inl (edge (h5 (by omega)))
    · obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := key rfl
      simp only [List.length_cons, List.length_nil] at h3 h4 h5
      by_cases hm' : m' = 2
      · exact .inl (edge (h5 hm'))
      · have hm1 : m' = 1 := by omega
        subst hm1
        have hfb' : b'.kind = .Float := by
          have hk' : (kinds c.pA)[j']? = some b'.kind := by
            unfold BeamcProofs.CertCheck.JccSteps.kinds
            rw [List.getElem?_map, hb', Option.map_some]
          rw [k1, List.getElem?_append_right (by rw [kinds_length]; omega), kinds_length, h2] at hk'
          simpa using hk'.symm
        have he2 : (kinds c.pA)[j' + 1]? = some .End := by
          rw [k1, h2, List.getElem?_append_right (by rw [kinds_length]; omega), kinds_length]
          rw [show c.pB.steps.val.length + 1 + 1 - c.pB.steps.val.length = 2 by omega]
          rfl
        unfold BeamcProofs.CertCheck.JccSteps.kinds at he2
        rw [List.getElem?_map] at he2
        cases hbe : c.pA.steps.val[j' + 1]? with
        | none => simp [hbe] at he2
        | some b'' =>
          rw [hbe, Option.map_some, Option.some.injEq] at he2
          exact .inr (.inl ⟨hr, ⟨cond, l, hop⟩, h2, b', b'', hb', hfb', hbe, he2⟩)
    · obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := key rfl
      simp only [List.length_cons, List.length_nil] at h3 h4 h5
      by_cases h : m' = 2
      · exact .inl (edge (h5 (by omega)))
      · exact .inr (.inr ⟨.inr (.inr (.inr ⟨cond, l, sb, hop, hsb⟩)), by omega⟩)

/-- **Two steps of one call, the first no `End`.** -/
theorem inner_next (ne : NoErr (W.C ci)) {j j' : Nat} {a : SymStep} (ha : steps[j]? = some a) (hk : a.kind ≠ .End)
    (hc : W.C ci j = some c) (hc' : W.C ci j' = some c) (hlt : j < j') :
    TailRes W c ∨ EdgeStep W c j' ∨ HandlerClobStep W c j' ∨ (LeadCall c ∧ j = c.pB.steps.val.length) := by
  -- the first step is one the call pushed itself
  have after : ∀ {i x}, steps[i]? = some x → W.C ci i = some c → i ≤ c.pA.steps.val.length := by
    intro i x hx h
    obtain ⟨c1, h1, o, -⟩ := I.get i x hx
    rw [h] at h1
    cases h1
    cases o with
    | stepped _ hj _ _ => omega
    | inCall _ hb _ _ => exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hb).1
  have hle := after (List.getElem?_eq_getElem (I.lt hc')) hc'
  obtain ⟨lo, b, hb, same⟩ : c.pB.steps.val.length ≤ j ∧ ∃ b, c.pA.steps.val[j]? = some b ∧ Same b a := by
    obtain ⟨c1, h1, o, -⟩ := I.get j a ha
    rw [hc] at h1
    cases h1
    cases o with
    | stepped _ hj _ _ => omega
    | inCall lo hb same _ => exact ⟨lo, _, hb, same⟩
  have hjA := (List.getElem?_eq_some_iff.mp hb).1
  by_cases pair : PairOp c.op
  swap
  · exfalso
    have h1 := isEnd_skel ((one_op_ie pair c.eq).new j b lo hb).2
    have h2 := same.1
    rw [h1] at h2
    exact hk (kind_of_skel h2 fun _ _ _ e => by cases e)
  -- a collection pushes its `Float` only
  have coll : ∀ (hl : LeadCall c), (∃ keep, mach_verify.segprod.push_rt_clobbers c.pB c.first c.prev keep =
      ok (.Ok (), c.pA, c.first', c.prev')) → LeadCall c ∧ j = c.pB.steps.val.length := by
    rintro hl ⟨keep, h⟩
    refine ⟨hl, ?_⟩
    rcases adds_clobbers h with ⟨n, -⟩ | ⟨-, ad⟩
    · exact absurd rfl (n ())
    · have := ad.length
      simp only [List.length_cons, List.length_nil] at this
      omega
  -- the call was not refused, nor did it end the walk
  have ans : ∀ (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ ∃ n, c.op = .GrowStack n),
      ∃ o, c.r = .Ok o := by
    intro ops
    rcases rt_answer hc ne (ops.imp_right .inl) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩ <;> exact ⟨_, hr⟩
  have e := c.eq
  rcases pair with ⟨f, n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨cond, l, hop⟩
  · rcases rt_answer hc ne (.inr (.inr ⟨f, n, hop⟩)) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
    · exfalso
      rw [hop] at e
      have h := one_op_len_CallFunc e _ hr (fun h => by cases h)
      rw [h] at hjA
      omega
    · exact .inl (tailRes_of hr ho)
  · obtain ⟨o, hr⟩ := ans (.inr ⟨n, hop⟩)
    rw [hr, hop] at e
    exact .inr (.inr (.inr (coll (.inl ⟨n, hop⟩) (BeamcProofs.RouteB.E2.one_op_growStack_pair e).2)))
  · obtain ⟨o, hr⟩ := ans (.inl ⟨_, n, hop, fun h => by cases h⟩)
    rw [hr, hop] at e
    exact .inr (.inr (.inr (coll (.inr (.inl ⟨n, hop⟩)) (BeamcProofs.RouteB.E2.one_op_yield_pair e).2)))
  · obtain ⟨o, hr⟩ := ans (.inl ⟨_, n, hop, fun h => by cases h⟩)
    rw [hr, hop] at e
    exact .inr (.inr (.inr (coll (.inr (.inr (.inl ⟨n, hop⟩))) (BeamcProofs.RouteB.E2.one_op_gcAlloc_pair e).2)))
  · rcases rt_answer hc ne (.inl ⟨_, n, hop, nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
    · exfalso
      rw [hr, hop] at e
      have hlen : c.pA.steps = c.pB.steps := by rw [(one_op_applyMfa_step e).2.1]
      rw [hlen] at hjA
      omega
    · exact .inl (tailRes_of hr ho)
  · rcases rt_answer hc ne (.inl ⟨_, n, hop, nofun⟩) with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
    · exfalso
      rw [hr, hop] at e
      have hlen : c.pA.steps = c.pB.steps := by rw [(one_op_applyFun_step e).2.2.1]
      rw [hlen] at hjA
      omega
    · exact .inl (tailRes_of hr ho)
  · exact .inr (inner_jcc I ne hop ha hk hc hc' hlt)

end Producer

/-! ## The next step of a path -/

/-- **The step a path visits next** is the one its step links to, or a `Branch`'s arm. -/
theorem armRun_succ {s : opt_verify.seg.Segment} {st : Nat} {arms : List U32} {tr : List (Nat × Nat)}
    (r : ArmRun s st arms tr) : ∀ {i n ch n' ch' : Nat}, tr[i]? = some (n, ch) → tr[i + 1]? = some (n', ch') →
      ∃ a, s.steps.val[n]? = some a ∧ ((a.kind ≠ .End ∧ (∀ cd t e, a.kind ≠ .Branch cd t e) ∧ n' = a.next.val) ∨
        ∃ cd t e, a.kind = .Branch cd t e ∧ n' = if ch = 0 then t.val else e.val) := by
  induction r with
  | stop _ _ => intro i n ch n' ch' _ h; simp at h
  | fail _ _ _ => intro i n ch n' ch' _ h; simp at h
  | @pass st stp rest tr hs hk hf r ih =>
    intro i n ch n' ch' h h'
    cases i with
    | succ i => exact ih (by simpa using h) (by simpa using h')
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, h2⟩ := armRun_head r
      rw [List.getElem?_cons_succ, h2] at h'
      cases h'
      exact ⟨stp, hs, .inl ⟨by rw [hk]; simp, by rw [hk]; simp, rfl⟩⟩
  | @float st stp rest tr hs hk hf r ih =>
    intro i n ch n' ch' h h'
    cases i with
    | succ i => exact ih (by simpa using h) (by simpa using h')
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, h2⟩ := armRun_head r
      rw [List.getElem?_cons_succ, h2] at h'
      cases h'
      exact ⟨stp, hs, .inl ⟨by rw [hk]; simp, by rw [hk]; simp, rfl⟩⟩
  | @branch st stp c th el a rest tr hs hk ha r ih =>
    intro i n ch n' ch' h h'
    cases i with
    | succ i => exact ih (by simpa using h) (by simpa using h')
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, h2⟩ := armRun_head r
      rw [List.getElem?_cons_succ, h2] at h'
      cases h'
      exact ⟨stp, hs, .inr ⟨c, th, el, hk, rfl⟩⟩
  | @plain st stp rest tr hs hk r ih =>
    intro i n ch n' ch' h h'
    cases i with
    | succ i => exact ih (by simpa using h) (by simpa using h')
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, h2⟩ := armRun_head r
      rw [List.getElem?_cons_succ, h2] at h'
      cases h'
      exact ⟨stp, hs, .inl ⟨fun e => by rw [e] at hk; exact hk, fun _ _ _ e => by rw [e] at hk; exact hk, rfl⟩⟩

/-- **The next step of a path, by its call**: the first of another call, or a later one of the same call, where the
step left is no `End`; and not over the arm a `Jcc` does not take (`First`). -/
theorem next_step {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment}
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci)) (sf : SegFwd s) {st : Nat}
    {arms : List U32} {tr : List (Nat × Nat)} (r : ArmRun s st arms tr) {i n ch n' ch' : Nat}
    (h : tr[i]? = some (n, ch)) (h' : tr[i + 1]? = some (n', ch')) {c c' : Call W.mf W.sigs W.atoms}
    (hc : W.C ci n = some c) (hc' : W.C ci n' = some c') :
    ∃ a, s.steps.val[n]? = some a ∧ n < n' ∧
      ((c' ≠ c ∧ n' = c'.pB.steps.val.length) ∨
        (c' = c ∧ (∀ cd t e, a.kind = .Branch cd t e → n' = t.val ∧ ch = 0) ∧
          (TailRes W c ∨ EdgeStep W c n' ∨ HandlerClobStep W c n' ∨ (LeadCall c ∧ n = c.pB.steps.val.length)))) := by
  obtain ⟨a, ha, h1⟩ := armRun_succ r h h'
  have none : ∀ {v : U32}, n' = v.val → v ≠ opt_verify.seg.NONE := by
    rintro v rfl rfl
    have := I.lt hc'
    have := I.cap
    omega
  obtain ⟨e1, e2⟩ := I.ent n a c ha hc
  have lt : n < n' := by
    rcases h1 with ⟨h1, h2, rfl⟩ | ⟨cd, t, e, hk, rfl⟩
    · refine (sf _ _ ha).1 ?_
      generalize a.kind = k at h1 h2
      cases k with
      | End => exact absurd rfl h1
      | Branch x y z => exact absurd rfl (h2 _ _ _)
      | Float => exact .inr rfl
      | _ => exact .inl trivial
    · obtain ⟨g1, g2⟩ := (sf _ _ ha).2 _ _ _ hk
      split <;> assumption
  refine ⟨a, ha, lt, ?_⟩
  by_cases hcc : c' = c
  · subst hcc
    have hkE : a.kind ≠ .End := by
      rcases h1 with ⟨h1, -⟩ | ⟨cd, t, e, hk, -⟩
      · exact h1
      · rw [hk]; simp
    refine .inr ⟨rfl, fun cd t e hk => ?_, inner_next I ne ha hkE hc hc' lt⟩
    rcases h1 with ⟨-, h2, -⟩ | ⟨cd', t', e', hk', hn⟩
    · exact absurd hk (h2 _ _ _)
    · rw [hk] at hk'
      cases hk'
      by_cases hz : ch = 0
      · rw [if_pos hz] at hn
        exact ⟨hn, hz⟩
      · -- the other arm enters its call at the first step, which is not after `n`
        exfalso
        rw [if_neg hz] at hn
        have h3 := (e2 _ _ _ hk).2 (none hn) c' (hn ▸ hc')
        have lo : c'.pB.steps.val.length ≤ n := by
          obtain ⟨lo, -⟩ := EmptyArm.branch_inCall I ha hk hc
          exact lo
        omega
  · refine .inl ⟨hcc, ?_⟩
    rcases h1 with ⟨-, -, hn⟩ | ⟨cd, t, e, hk, hn⟩
    · rw [hn] at hc' ⊢
      exact e1 (none hn) c' hc' hcc
    · by_cases hz : ch = 0
      · rw [if_pos hz] at hn
        rw [hn] at hc' ⊢
        exact (e2 _ _ _ hk).1 (none hn) c' hc' hcc
      · rw [if_neg hz] at hn
        rw [hn] at hc' ⊢
        exact (e2 _ _ _ hk).2 (none hn) c' hc'

end BeamcProofs.RouteB.Checker.EmptyInner
