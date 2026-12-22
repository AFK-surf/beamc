import BeamcProofs.CertCheck.SegprodLinkWalk

/-! # The steps of a tail resolver call (TAIL-BARRIER-FIRST, SEGPROD, P4)

`segprod`'s `TailMfa` arm (`CallFunc` on the packed resolver, returning `Done`) pushes three steps
in one call: its `Barrier`, the `FrameExit`'s `Float` and the `End`. Over the producer's table
(`SegprodTrace.Inv`), a step whose call is a tail resolver call is one of the three, by position:
the `Barrier` at `n`, the `Float` at `n + 1`, the `End` at `n + 2` (`n` the step count at the
call's start). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String} {p0 : mach_verify.segprod.Prod}

/-- `skel` only forgets a branch's arms. -/
theorem kind_of_skel {k k' : StepKind} (h : skel k = skel k') (nb : ∀ c t e, k ≠ .Branch c t e) :
    k' = k := by
  cases k with
  | Branch c t e => exact absurd rfl (nb c t e)
  | _ => cases k' <;> simp_all [skel]

/-- **A tail resolver call's steps** (TAIL-BARRIER-FIRST): the call pushed exactly three, and the
step at `j` is its `Barrier` at `n`, its `Float` at `n + 1` or its `End` at `n + 2`. The call reads
its `FrameExit` at `pos + 3`, of the function's own frame, at the offset `-frame_size`. -/
theorem tail_steps {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {j : Nat} {c : Call mf sigs atoms}
    (hc : C j = some c) (ht : TailCall c) :
    c.pA.steps.val.length = c.pB.steps.val.length + 3 ∧
      mf.ops.val[c.pos.val + 3]? = some (.FrameExit mf.frame_size) ∧
      c.sp.val = -(mf.frame_size.val : Int) ∧
      ∃ a, steps[j]? = some a ∧
        ((j = c.pB.steps.val.length ∧
            ∃ imm args roots, a.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm args roots) ∨
          (j = c.pB.steps.val.length + 1 ∧ a.kind = .Float) ∨
          (j = c.pB.steps.val.length + 2 ∧ a.kind = .End)) := by
  obtain ⟨hr, func, k, hf, hop⟩ := ht
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfe, hsp, _, args, imm, roots,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hlen, s0, s1, s2, _⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf heq
  refine ⟨hlen, hfe, hsp, ?_⟩
  have hj : j < steps.length := I.lt hc
  have ha : steps[j]? = some steps[j] := List.getElem?_eq_getElem hj
  refine ⟨_, ha, ?_⟩
  obtain ⟨c', hc', o, -⟩ := I.get j _ ha
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
  | @inCall lo b hb same pre =>
    have hlt : j < c.pA.steps.val.length := (List.getElem?_eq_some_iff.mp hb).1
    have hcase : j = c.pB.steps.val.length ∨ j = c.pB.steps.val.length + 1 ∨
        j = c.pB.steps.val.length + 2 := by omega
    rcases hcase with e | e | e
    · refine .inl ⟨e, imm, args, roots, ?_⟩
      rw [e, s0] at hb
      cases hb
      exact kind_of_skel same.1 (fun _ _ _ h => by cases h)
    · refine .inr (.inl ⟨e, ?_⟩)
      rw [e, s1] at hb
      cases hb
      exact kind_of_skel same.1 (fun _ _ _ h => by cases h)
    · refine .inr (.inr ⟨e, ?_⟩)
      rw [e, s2] at hb
      cases hb
      exact kind_of_skel same.1 (fun _ _ _ h => by cases h)

/-- **The walk goes from a tail resolver call's `Barrier` to its `Float`**: the call links its three steps in a row
(`E2.one_op_applyMfaPacked_tail`), and the walk that ended there relinks none (`Inv.stay`). -/
theorem tail_next {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {c : Call mf sigs atoms} (hc : C c.pB.steps.val.length = some c)
    (ht : TailCall c) {a : SymStep} (ha : steps[c.pB.steps.val.length]? = some a)
    (hne : a.next ≠ opt_verify.seg.NONE) : a.next.val = c.pB.steps.val.length + 1 := by
  obtain ⟨hr, func, k, hf, hop⟩ := ht
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, x, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hx, _, hlen, s0, _⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf heq
  have h := (I.stay _ a c ha hc (Or.inl (by omega)) (.inr hr) hne).2 (fun _ _ h => by rw [hr] at h; cases h) _ s0
  rw [h]
  exact hx

/-- **A tail resolver call's `Barrier` step** (for SRC-RET, LV): the step at `n` is the resolver's
barrier with the call's own operands and writes, so its operands are the target's `n` x registers
(`xreg_words`) and its writes `call_clobbers [rets[0]]`, on the call's producer state with the
resolver recorded. -/
theorem tail_barrier {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {c : Call mf sigs atoms}
    (hc : C c.pB.steps.val.length = some c) (ht : TailCall c) :
    ∃ a m f n imm args roots r0 ar1 ar2, steps[c.pB.steps.val.length]? = some a ∧
      a.kind = .Barrier mach_verify.segprod.B_CALL_BIF imm args roots ∧
      imm.val = [UScalar.cast .U64 m, UScalar.cast .U64 f] ∧
      mach_verify.segprod.xreg_words c.arB n = ok (.Ok args, ar1) ∧
      c.pB.ri.rets.val[0]? = some r0 ∧
      mach_verify.segprod.call_clobbers
        { c.pB with resolved := some (m, f, n), resolver_pos := c.pos } ar1
        (Array.to_slice (Array.make 1#usize [UScalar.cast .U32 r0])) = ok (a.writes, ar2) := by
  obtain ⟨hr, func, k, hf, hop⟩ := ht
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨_, _, m, f, n, _, _, _, _, _, _, _, _, _, args, imm, roots, ws, _, _, r0, _, _, _, _, _,
    ar1, ar2, _, _, hx, himm, hr0, hws, _, _, _, _, _, _, _, _, _, s0, _⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf heq
  have hlt := I.lt hc
  have ha : steps[c.pB.steps.val.length]? = some steps[c.pB.steps.val.length] :=
    List.getElem?_eq_getElem hlt
  obtain ⟨c', hc', o, -⟩ := I.get _ _ ha
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
  | @inCall lo b hb same pre =>
    rw [s0] at hb
    cases hb
    refine ⟨_, m, f, n, imm, args, roots, r0, ar1, ar2, ha,
      kind_of_skel same.1 (fun _ _ _ h => by cases h), himm, hx, hr0, ?_⟩
    rw [← same.2.1]
    exact hws

/-- **The step a walk enters a tail resolver call at is its `Barrier`**: the segment's first step
(`j = 0`), or one linked from another call's step (`Inv.ent`). -/
theorem tail_step_zero {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C) {c : Call mf sigs atoms} (hc : C 0 = some c)
    (ht : TailCall c) : c.pB.steps.val.length = 0 := by
  obtain ⟨-, -, -, a, -, h⟩ := tail_steps I hc ht
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

end BeamcProofs.CertCheck.SegprodTrace
