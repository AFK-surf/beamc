import BeamcProofs.CertCheck.EndFrom
import BeamcProofs.RouteB.Checker.EdgeLand

/-!
# The op at a piece's last step, by its kind (CUT-P-ENDS, WHOLE-STEP; LV)

`StepW` splits a step by its kind (`WProg.kind`), read off the segment's end; the arms ask for the machine's op there.
`op_ret`, `op_tail`, `op_raise`: a step of the kind `.ret` is a `Ret`, a tail call of the packed resolver or a `Trap`,
one of the kind `.tail` a `TailJmpFunc`, one of the kind `.raise` a `CallRt Raise` (`EndFrom.end_from`; the edges, which
are `.plain`, by `EdgeLand`). Such a step is its path's last (`last_of_kind`), so `EmptyEnd.path_last` gives the accepted
run and the call there.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.EndKind

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.JccSteps (inCall_end jcc_end)
open BeamcProofs.CertCheck.RetAt (pushed_end)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeLand (EdgePushed jmp_pushed label_pushed)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The kind and the segment's end -/

/-- **The step kind of a segment's end.** -/
def kindOfEnd : opt_verify.seg.SegEnd → CutWhole.StepKind
  | .Return _ => .ret
  | .TailCall _ _ _ => .tail
  | .Raise _ _ => .raise
  | .Unreachable => .ret
  | .Edge _ _ => .plain

/-- **An `End` step's kind is its entry's.** -/
theorem kind_of_entry {s : opt_verify.seg.Segment} (hs : s.ends.val.Pairwise (fun a b => a.1.val < b.1.val))
    {n : Nat} {a : SymStep} (ha : s.steps.val[n]? = some a) (hE : a.kind = .End) {v : U32}
    {e : opt_verify.seg.SegEnd} (hm : (v, e) ∈ s.ends.val) (hv : v.val = n) : kindOfStep s n = kindOfEnd e := by
  subst hv
  unfold kindOfStep
  rw [ha]
  simp only [hE]
  cases hf : s.ends.val.reverse.find? (fun x => x.1.val = v.val) with
  | none =>
    have := List.find?_eq_none.mp hf (v, e) (List.mem_reverse.mpr hm)
    simp at this
  | some x =>
    obtain ⟨v1, e1⟩ := x
    have hv : v1 = v := UScalar.eq_of_val_eq (by simpa using List.find?_some hf)
    subst hv
    have h1 := BeamcProofs.CertCheck.SegEnds.end_of_entry (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)) hs
    have h2 := BeamcProofs.CertCheck.SegEnds.end_of_entry hm hs
    rw [h1] at h2
    simp only [Result.ok.injEq, Option.some.injEq] at h2
    subst h2
    cases e1 <;> rfl

section Op
variable {W : SegCalls} {s : opt_verify.seg.Segment} {C : Nat → Option (Call W.mf W.sigs W.atoms)}

/-- **The `End` of a `Label`, a `Jmp` or a `Jcc` is an edge.** -/
theorem kind_edge {ci : Usize}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) s.steps.val s.ends.val) {n : Nat} {a : SymStep} (ha : s.steps.val[n]? = some a)
    (hE : a.kind = .End) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci n = some c)
    (ops : (∃ l, c.op = .Label l) ∨ (∃ l, c.op = .Jmp l) ∨ ∃ cond l, c.op = .Jcc cond l) :
    kindOfStep s n = .plain := by
  have heq := c.eq
  -- the edge of a call that pushed one step
  have one : ∀ {l : U32}, (∀ kind ws, c.r ≠ .Ok (.Step kind ws)) ∧
      (c.pB.steps.val.length < c.pA.steps.val.length → EdgePushed c.pB c.pA W.mf c.sp l) → kindOfStep s n = .plain := by
    rintro l ⟨np, hp⟩
    obtain ⟨c1, hc1, o, -⟩ := I.get n a ha
    rw [hc] at hc1
    cases hc1
    cases o with
    | stepped hr _ _ _ => exact absurd hr (np _ _)
    | @inCall lo b hb same pre =>
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨cc, -, -, -, i, hi, hl, he⟩ := hp (by omega)
      exact kind_of_entry en.sorted ha hE ((en.calls n c hc).subset
        (by rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _))) (by omega)
  rcases ops with ⟨l, h⟩ | ⟨l, h⟩ | ⟨cond, l, h⟩
  · rw [h] at heq
    exact one (label_pushed heq)
  · rw [h] at heq
    exact one (jmp_pushed heq)
  · obtain ⟨lo, b1, hb, hbk⟩ := inCall_end I ha hE hc h
    obtain ⟨-, l2, _, e1, v, -, -, -, -, -, -, hv, he⟩ := jcc_end c h lo hb hbk
    exact kind_of_entry en.sorted ha hE ((en.calls n c hc).subset
      (by rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _))) hv

/-- **An `End` step that is no edge**: its entry is the one its op makes. -/
theorem end_entry {ci : Usize}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) s.steps.val s.ends.val) {n : Nat} {a : SymStep} (ha : s.steps.val[n]? = some a)
    (hE : a.kind = .End) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci n = some c)
    (np : kindOfStep s n ≠ .plain) : ∃ e, kindOfStep s n = kindOfEnd e ∧ EndFrom c.op e := by
  obtain ⟨v, e, hm, hv, he⟩ := end_from I en ha hE hc
    (fun l h => np (kind_edge I en ha hE hc (.inl ⟨l, h⟩)))
    (fun l h => np (kind_edge I en ha hE hc (.inr (.inl ⟨l, h⟩))))
    fun cond l h => np (kind_edge I en ha hE hc (.inr (.inr ⟨cond, l, h⟩)))
  exact ⟨e, kind_of_entry en.sorted ha hE hm hv, he⟩

/-- **At a `.ret` step the op is a `Ret`, a call the producer reads as a tail resolver's (`CallFunc`, `CallRt
ApplyMfa`),
or a `Trap`.** -/
theorem op_ret {ci : Usize}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) s.steps.val s.ends.val) {n : Nat} {a : SymStep} (ha : s.steps.val[n]? = some a)
    (hE : a.kind = .End) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci n = some c) (hk : kindOfStep s n = .ret) :
    c.op = .Ret ∨ ((∃ f k, c.op = .CallFunc f k) ∨ (∃ k, c.op = .CallRt .ApplyMfa k) ∨
      ∃ k, c.op = .CallRt .ApplyFun k) ∨ c.op = .Trap := by
  obtain ⟨e, h1, h2⟩ := end_entry I en ha hE hc (by rw [hk]; simp)
  rw [hk] at h1
  cases hop : c.op <;> rw [hop] at h2 <;> simp only [EndFrom] at h2 <;> try exact h2.elim
  case CallRt s k =>
    rcases h2 with ⟨-, _, _, rfl⟩ | ⟨rfl | rfl, -⟩
    · cases h1
    · exact .inr (.inl (.inr (.inl ⟨k, rfl⟩)))
    · exact .inr (.inl (.inr (.inr ⟨k, rfl⟩)))
  case TailJmpFunc => obtain ⟨_, _, rfl⟩ := h2; cases h1
  case CallFunc f k => exact .inr (.inl (.inl ⟨f, k, rfl⟩))
  case Ret => exact .inl rfl
  case Trap => exact .inr (.inr rfl)

/-- **At a `.tail` step the op is a `TailJmpFunc`.** -/
theorem op_tail {ci : Usize}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) s.steps.val s.ends.val) {n : Nat} {a : SymStep} (ha : s.steps.val[n]? = some a)
    (hE : a.kind = .End) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci n = some c) (hk : kindOfStep s n = .tail) :
    ∃ f, c.op = .TailJmpFunc f := by
  obtain ⟨e, h1, h2⟩ := end_entry I en ha hE hc (by rw [hk]; simp)
  rw [hk] at h1
  cases hop : c.op <;> rw [hop] at h2 <;> simp only [EndFrom] at h2 <;> try exact h2.elim
  case CallRt => rcases h2 with ⟨-, _, _, rfl⟩ | ⟨-, _, rfl⟩ <;> cases h1
  case TailJmpFunc f => exact ⟨f, rfl⟩
  case CallFunc => obtain ⟨_, rfl⟩ := h2; cases h1
  case Ret => obtain ⟨_, rfl⟩ := h2; cases h1
  case Trap => subst h2; cases h1

/-- **At a `.raise` step the op is a `CallRt Raise`.** -/
theorem op_raise {ci : Usize}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) s.steps.val s.ends.val) {n : Nat} {a : SymStep} (ha : s.steps.val[n]? = some a)
    (hE : a.kind = .End) {c : Call W.mf W.sigs W.atoms} (hc : W.C ci n = some c) (hk : kindOfStep s n = .raise) :
    ∃ k, c.op = .CallRt .Raise k := by
  obtain ⟨e, h1, h2⟩ := end_entry I en ha hE hc (by rw [hk]; simp)
  rw [hk] at h1
  cases hop : c.op <;> rw [hop] at h2 <;> simp only [EndFrom] at h2 <;> try exact h2.elim
  case CallRt sym k =>
    rcases h2 with ⟨rfl, -⟩ | ⟨-, _, rfl⟩
    · exact ⟨k, rfl⟩
    · cases h1
  case TailJmpFunc => obtain ⟨_, _, rfl⟩ := h2; cases h1
  case CallFunc => obtain ⟨_, rfl⟩ := h2; cases h1
  case Ret => obtain ⟨_, rfl⟩ := h2; cases h1
  case Trap => subst h2; cases h1

end Op

/-! ## Such a step is the path's last -/

/-- The steps of an arm run before its last are no `End`. -/
theorem armRun_inner {s : opt_verify.seg.Segment} {st : Nat} {arms : List U32} {tr : List (Nat × Nat)}
    (r : BeamcProofs.CertCheck.ArmsReach.ArmRun s st arms tr) : ∀ i n ch, i + 1 < tr.length → tr[i]? = some (n, ch) →
      ∃ a, s.steps.val[n]? = some a ∧ a.kind ≠ .End := by
  have more : ∀ {st ch0 : Nat} {a : SymStep} {t : List (Nat × Nat)}, s.steps.val[st]? = some a → a.kind ≠ .End →
      (∀ i n ch, i + 1 < t.length → t[i]? = some (n, ch) → ∃ a, s.steps.val[n]? = some a ∧ a.kind ≠ .End) →
      ∀ i n ch, i + 1 < ((st, ch0) :: t).length → ((st, ch0) :: t)[i]? = some (n, ch) →
        ∃ a, s.steps.val[n]? = some a ∧ a.kind ≠ .End := by
    intro st ch0 a t hs hk ih i n ch hi hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hn
      exact ⟨a, hn.1 ▸ hs, hk⟩
    | succ j =>
      rw [List.length_cons] at hi
      exact ih j n ch (by omega) (by simpa using hn)
  induction r with
  | stop hs hk => intro i n ch hi; simp at hi
  | fail hs hk hf => intro i n ch hi; simp at hi
  | pass hs hk _ r ih => exact more hs (by rw [hk]; simp) ih
  | float hs hk _ r ih => exact more hs (by rw [hk]; simp) ih
  | branch hs hk _ r ih => exact more hs (by rw [hk]; simp) ih
  | plain hs hk r ih => exact more hs (fun h => by rw [h] at hk; exact hk) ih

/-- **A return, a tail call and a raise are their path's last step.** -/
theorem last_of_kind {World : Type} {P : WProg World} (tr : P.TraceOk) {g : Nat} {p : CPath} (hp : p ∈ P.paths g)
    {i : Nat} (hk : P.kind g p i = .ret ∨ P.kind g p i = .tail ∨ P.kind g p i = .raise) :
    ¬ i + 1 < p.shape.len := by
  intro hlt
  obtain ⟨⟨arms, r⟩, hl, -⟩ := tr.1 g p hp
  rw [hl] at hlt
  have hit : i < (P.trace g p).length := by omega
  obtain ⟨a, ha, hne⟩ := armRun_inner r i ((P.trace g p)[i]).1 ((P.trace g p)[i]).2 hlt
    (by rw [List.getElem?_eq_getElem hit])
  unfold WProg.kind kindOfTrace at hk
  rw [List.getElem?_eq_getElem hit] at hk
  simp only [Option.map_some, Option.getD_some] at hk
  unfold kindOfStep at hk
  rw [ha] at hk
  simp only at hk
  cases hak : a.kind with
  | End => exact hne hak
  | Barrier b r1 r2 v =>
    rw [hak] at hk
    simp only at hk
    split at hk
    · simp at hk
    · split at hk <;> simp at hk
  | _ => rw [hak] at hk; simp at hk

end BeamcProofs.RouteB.Checker.EndKind
