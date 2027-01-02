import BeamcProofs.CertCheck.SegprodErr
import BeamcProofs.RouteB.Checker.ResolverTgt

/-!
# `TgtPc` at the restart after any event (OPEN-SIDE, SEGPROD, P4)

`StayTgt.pc` (a `Gc` event) and `CallTgt.pc` (a paired barrier) at a macro step (`MTrace.hop`), by the op of the event
step's call (`SegprodEvent.event_op`):

* a `Jcc` to a cold stub (`jcc_event`), back at the stub's label: `tgtPc_stubGoto`, or `tgtPc_stubEdge` at a cut;
* a resolver, `tgtPc_tailResolver` when its call ended the walk (`tailRes_of`), `tgtPc_resolver` when not;
* any other runtime call: `tgtPc_row`.

A compiled function's call is no macro step but a `Returns`: `BarTgtRun.callTgt_run`.

The event's call was not refused: the function was accepted (`TableOf.noErr`, `SegprodErr`).

Named premises: `uniq`, only the packed resolver's id has its row; what `ResolverTgt` and `StubEdge` ask (`ret`,
`stub`); `xa`, a dynamic apply that found an export is no event: its `CallInd` enters the export.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.EventTgt

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove (restart)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The event step's call -/

section Walk
variable {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {y y' : WState} {a : SymStep}
  {c : Call W.mf W.sigs W.atoms} (S : StepTo W ci s y y' a c)
  (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
include S I

/-- The next step's call, further on. -/
theorem next_call (sf : SegFwd s) : ∃ c', W.C ci y'.2.2.1.step.val = some c' ∧ Follows W.p0 c c' ∧
    y.2.2.1.step.val < y'.2.2.1.step.val := by
  have hne : y'.2.2.1.step ≠ opt_verify.seg.NONE := by
    intro e
    have h1 := S.lt
    have h2 := I.cap
    rw [e] at h1
    omega
  obtain ⟨c', hc', hf, -⟩ := event_follows I ⟨a, S.at_, S.next⟩ hne S.call
  exact ⟨c', hc', hf, by rw [S.next]; exact (sf _ _ S.at_).1 (.inl S.plain)⟩

omit S I in
/-- **A runtime call or a compiled function's call** hands its step back, or is a tail call's resolver. -/
theorem rt_answer {j : Nat} (hc : W.C ci j = some c) (ne : NoErr (W.C ci))
    (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n) :
    (∃ kind ws, c.r = .Ok (.Step kind ws)) ∨
      c.r = .Ok .Done ∧ BeamcProofs.RouteB.E2.ResOp c.op := by
  cases hr : c.r with
  | Err e =>
    exfalso
    have e0 := ne _ _ _ hc hr
    have h := c.eq
    rcases ops with ⟨sym, k, hop, hs⟩ | ⟨n, hop⟩ | ⟨f, n, hop⟩ <;> rw [hop] at h
    · exact one_op_nz_CallRt hs h _ hr e0
    · exact one_op_nz_GrowStack h _ hr e0
    · exact one_op_nz_CallFunc h _ hr e0
  | Ok o =>
    cases o with
    | Step kind ws => exact .inl ⟨kind, ws, rfl⟩
    | Goto q =>
      exfalso
      rcases goto_op c hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        rcases ops with ⟨_, _, e, -⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases h.symm.trans e
    | Done =>
      have e := c.eq
      rw [hr] at e
      rcases ops with ⟨sym, k, hop, hs⟩ | ⟨n, hop⟩ | ⟨f, n, hop⟩
      · rw [hop] at e
        by_cases ha : sym = .ApplyMfa
        · exact .inr ⟨rfl, .inr (.inl ⟨k, by rw [hop, ha]⟩)⟩
        · by_cases hf : sym = .ApplyFun
          · exact .inr ⟨rfl, .inr (.inr ⟨k, by rw [hop, hf]⟩)⟩
          · exact absurd rfl (one_op_nd_CallRt hs ha hf e)
      · rw [hop] at e
        obtain ⟨⟨_, h⟩, -⟩ := BeamcProofs.RouteB.E2.one_op_growStack_pair e
        cases h
      · refine .inr ⟨rfl, .inl ⟨f, n, ?_, hop⟩⟩
        rw [hop] at e
        by_cases direct : f.val < 4294967040
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
            BeamcProofs.RouteB.E2.one_op_callFunc direct e
          cases h
        obtain ⟨t1, ht1⟩ : ∃ t, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok t := by
          have h := e
          unfold mach_verify.segprod.one_op at h
          dsimp only at h
          obtain ⟨t, ht, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact ⟨t, ht⟩
        by_cases n1 : f = t1
        · subst n1
          exact absurd rfl (call_bif_direct_nd (BeamcProofs.RouteB.E2.one_op_callBifDirect ht1 e).2.2)
        obtain ⟨t2, ht2⟩ : ∃ t, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t := by
          have h := e
          unfold mach_verify.segprod.one_op at h
          dsimp only at h
          obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          rw [ht1] at ht
          cases Result.ok_injective ht
          rw [if_neg n1] at h
          obtain ⟨t, ht, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact ⟨t, ht⟩
        by_cases n2 : f = t2
        · rw [n2]
          exact ht2
        · exact (one_op_native_absurd ht1 ht2 n1 n2 (by omega) e).elim

/-- `rt_answer` at an event step. -/
theorem rt_step (ne : NoErr (W.C ci))
    (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n) :
    (∃ kind ws, c.r = .Ok (.Step kind ws)) ∨
      c.r = .Ok .Done ∧ BeamcProofs.RouteB.E2.ResOp c.op :=
  rt_answer S.call ne ops

omit S I in
/-- **A resolver's call that ended the walk is a tail call's** (`TailRes`), with the ops it read. -/
theorem tailRes_of (hr : c.r = .Ok .Done) (ho : BeamcProofs.RouteB.E2.ResOp c.op) : TailRes W c := by
  have e := c.eq
  rw [hr] at e
  obtain ⟨l, m, o1, o2, o3, o4⟩ := tail_ops (BeamcProofs.RouteB.E2.one_op_tailRes ho e).1
  exact ⟨hr, ho, l, m, o1, o2, o3, o4⟩

open BeamcProofs.CertCheck.JccSteps in
omit S I in
/-- A step a `Jcc` pushed, by its place among the kinds the call added. -/
theorem kind_at {j : Nat} {b : SymStep} (lo : c.pB.steps.val.length ≤ j) (hb : c.pA.steps.val[j]? = some b)
    {L : List opt_verify.seg.StepKind} (k : kinds c.pA = kinds c.pB ++ L) :
    ∃ m, j = c.pB.steps.val.length + m ∧ L[m]? = some b.kind := by
  refine ⟨j - c.pB.steps.val.length, by omega, ?_⟩
  have h : (kinds c.pA)[j]? = some b.kind := by
    unfold kinds
    rw [List.getElem?_map, hb, Option.map_some]
  rwa [k, List.getElem?_append_right (by rw [kinds_length]; exact lo), kinds_length] at h

open BeamcProofs.CertCheck.JccSteps in
/-- **An event at a `Jcc` is its cold stub's `Gc`**, and the walk goes on where the stub jumps back to, or at the call's
own `End Edge` when that is a cut. -/
theorem jcc_event (sf : SegFwd s) {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) :
    ∃ sb, mach_verify.segprod.stub_at c.pB W.mf l = ok (some sb) ∧ ((∃ q, c.r = .Ok (.Goto q)) ∨
      (W.C ci y'.2.2.1.step.val = some c ∧ ∃ a', s.steps.val[y'.2.2.1.step.val]? = some a' ∧ a'.kind = .End)) := by
  obtain ⟨c', hc', hf, fwd⟩ := next_call S I sf
  have sh := call_shape c ho
  have nst : ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
    rcases sh with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · intro k ws e
      rw [h] at e
      cases e
  -- the event's step is one the call pushed
  have hin : ∀ {j : Nat} {x : SymStep}, s.steps.val[j]? = some x → W.C ci j = some c →
      c.pB.steps.val.length ≤ j ∧ ∃ b, c.pA.steps.val[j]? = some b ∧ Same b x := by
    intro j x hx hcx
    obtain ⟨c1, h1, o, -⟩ := I.get j x hx
    rw [hcx] at h1
    cases h1
    cases o with
    | stepped h _ _ _ => exact absurd h (nst _ _)
    | inCall lo hb same _ => exact ⟨lo, _, hb, same⟩
  obtain ⟨lo, b, hb, same⟩ := hin S.at_ S.call
  have hbp : BeamcProofs.CertCheck.ArmsReach.Plain b.kind := by
    have h1 := same.1
    have h2 := S.plain
    generalize a.kind = k at h1 h2
    generalize b.kind = k' at h1 ⊢
    cases k <;> cases k' <;> simp_all [skel, BeamcProofs.CertCheck.ArmsReach.Plain]
  have no : ∀ {L}, kinds c.pA = kinds c.pB ++ L → ¬ ∀ k ∈ L, ¬ BeamcProofs.CertCheck.ArmsReach.Plain k := by
    intro L k h
    obtain ⟨m, -, hm⟩ := kind_at lo hb k
    exact h _ (List.mem_of_getElem? hm) hbp
  have pF : ¬ BeamcProofs.CertCheck.ArmsReach.Plain .Float := id
  have pE : ¬ BeamcProofs.CertCheck.ArmsReach.Plain .End := id
  have pB : ∀ x t e, ¬ BeamcProofs.CertCheck.ArmsReach.Plain (.Branch x t e) := fun _ _ _ => id
  obtain ⟨o, ho'⟩ := jcc_stub c ho (Nat.lt_of_le_of_lt lo (List.getElem?_eq_some_iff.mp hb).1)
  cases o with
  | none =>
    exfalso
    rcases sh with ⟨-, -, -, h4⟩ | ⟨-, l', ks, ⟨e, v, ⟨k1, -⟩, -⟩, hl⟩
    · obtain ⟨ks, k1, rfl | ⟨x, t, e, rfl⟩ | ⟨_, x, t, e, -, -, rfl⟩⟩ := h4 ho'
      · exact no k1 (by simp)
      · exact no k1 (by simpa using pB x t e)
      · refine no k1 fun k hk => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact pB _ _ _
        · exact pF
    · rcases hl with ⟨-, -, x, t, e', rfl | rfl⟩ | ⟨sb, h, -⟩
      · refine no k1 fun k hk => ?_
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact pB _ _ _
        · exact pE
      · refine no k1 fun k hk => ?_
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · exact pB _ _ _
        · exact pF
        · exact pE
      · rw [ho'] at h
        cases Result.ok_injective h
  | some sb =>
    refine ⟨sb, ho', ?_⟩
    rcases sh with ⟨-, -, h3, -⟩ | ⟨hr, l', ks, ⟨e, v, ⟨k1, -⟩, -⟩, hl⟩
    · left
      obtain ⟨ks, k1, ⟨x1, x2, x3, x4, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := h3 ⟨sb, ho'⟩
      · -- the `Gc` is the call's last step, so the walk leaves the call
        obtain ⟨m, hj, hm⟩ := kind_at lo hb k1
        have hl := congrArg List.length k1
        rw [List.length_append, kinds_length, kinds_length] at hl
        simp only [List.length_cons, List.length_nil] at hl
        have hj1 : y.2.2.1.step.val + 1 = c.pA.steps.val.length := by
          rcases m with _ | _ | m
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
            rw [← hm] at hbp
            exact (pF hbp).elim
          · omega
          · simp at hm
        rcases hf with rfl | ⟨x, hx, -⟩
        · obtain ⟨-, b', hb', -⟩ := hin (List.getElem?_eq_getElem S.lt) hc'
          have := (List.getElem?_eq_some_iff.mp hb').1
          omega
        · unfold Call.exit at hx
          cases hrr : c.r with
          | Err e => rw [hrr] at hx; cases hx
          | Ok o =>
            cases o with
            | Step k ws => exact absurd hrr (nst k ws)
            | Goto q => exact ⟨q, rfl⟩
            | Done => rw [hrr] at hx; cases hx
      · exact (no k1 (by simp)).elim
      · exact (no k1 (by simpa using pF)).elim
    · right
      rcases hl with ⟨h, -⟩ | ⟨sb', -, -, x1, x2, x3, x4, rfl⟩
      · rw [ho'] at h
        cases Result.ok_injective h
      obtain rfl : c = c' := by
        rcases hf with h | ⟨x, hx, -⟩
        · exact h
        · unfold Call.exit at hx
          rw [hr] at hx
          cases hx
      refine ⟨hc', _, List.getElem?_eq_getElem S.lt, ?_⟩
      obtain ⟨lo', b', hb', same'⟩ := hin (List.getElem?_eq_getElem S.lt) hc'
      obtain ⟨m, hj, hm⟩ := kind_at lo hb k1
      obtain ⟨m', hj', hm'⟩ := kind_at lo' hb' k1
      have hm1 : m ≠ 0 := by
        rintro rfl
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hm
        rw [← hm] at hbp
        exact pF hbp
      have hk : b'.kind = .End := by
        rcases m' with _ | _ | _ | m'
        · omega
        · omega
        · simpa using hm'.symm
        · simp at hm'
      have h := same'.1
      rw [hk] at h
      exact kind_of_skel h fun _ _ _ e => by cases e

end Walk

/-! ## The macro step -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- What the machine calls at a producer's runtime call. -/
theorem callee_of {g : Nat} (T : TableOf P g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨ ∃ f n, c.op = .CallFunc f n)
    (nc : ∀ f n, c.op = .CallFunc f n → P.tbl.thunkOf f.val ≠ none) :
    ∃ cal, P.tbl.calleeAt P.prog g c.pos.val = some cal ∧
      ∀ k, cal = .thunk k → ∃ f n, c.op = .CallFunc f n ∧ P.tbl.thunkOf f.val = some k := by
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  unfold MachEv.AbiTable.calleeAt
  rw [hopc]
  rcases ops with ⟨sym, k, h, -⟩ | ⟨n, h⟩ | ⟨f, n, h⟩
  · rw [h]
    exact ⟨_, rfl, fun _ e => by cases e⟩
  · rw [h]
    exact ⟨_, rfl, fun _ e => by cases e⟩
  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (nc f n h)
    rw [h]
    refine ⟨.thunk k, by simp [hk], fun k' e => ?_⟩
    cases e
    exact ⟨f, n, rfl, hk⟩

section Run
variable {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) (hP : ProducerOf P)
  {g : Nat} (T : TableOf P g) (Sh : P.Shared) (hg : g < P.nfun)
include h0 hz hP T Sh hg

/-- **`TgtPc` at the restart after an event at a macro step** (`StayTgt.pc` / `CallTgt.pc`): `k` to the next boundary
`k'`. `nc`: the event's call is no compiled function's (`BarTgtRun.callTgt_run`). `next`: its row resumes at the next
op (all but the receive wait's, `ResolverTgt.abiTable_next`). `stub`: a cold stub's own run is back at its label. -/
theorem tgtPc_event (F : FnFacts P g) (A : BeamcProofs.Sim.F0.ArchOk P.arch) (hrc : P.arch.retReg ≠ P.arch.ctxReg)
    (hrh : P.arch.retReg ∉ P.arch.havoc) {len : Nat} (RO : ResolverOk P τ.st len) (CL : CutLabels P g)
    (uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    {k k' : Nat} (hlt : k < k') (hlen : k' ≤ len) (hin : InLen τ.len k') (hB : B P τ.st k')
    (nB : ∀ j, k < j → j < k' → ¬ B P τ.st j) (R : BranchRun P τ.st k)
    {pin : EntryPin} {ci : Usize} {y y' : WState} (hs : ci.val < (P.X g).segs.val.length)
    (ht : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) {a : SymStep} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (S : StepTo (P.W g) ci (P.X g).segs.val[ci.val] y y' a c) (sf : SegFwd (P.X g).segs.val[ci.val])
    (spR : c.pB.ri.sp.val = (P.X g).arch.spReg) (ctxR : c.pB.ri.ctx.val = (P.X g).arch.ctxReg)
    (nc : ∀ f n, c.op = .CallFunc f n → P.tbl.thunkOf f.val ≠ none)
    (next : ∀ cal, P.tbl.calleeAt P.prog g c.pos.val = some cal → (P.tbl.row cal).resumes = .next)
    (ret : ∀ i, k ≤ i → i < k' → (τ.st i).m.pc = c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0)
    (xa : (∃ n, c.op = .CallRt .ApplyMfa n ∨ c.op = .CallRt .ApplyFun n) ∨
        (∃ f n, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ c.op = .CallFunc f n) →
      ∀ i, k' = i + 4 → Resolved P τ.st i → (τ.st i).func = g → (τ.st i).m.pc = c.pos.val →
        (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret)
    (stub : ∀ cond l sb, c.op = .Jcc cond l →
      mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) →
        AtBack P (τ.st k') sb ∧ ∃ p, BackAtPc (P.X g) (τ.st k) (τ.st k') c.sp p) :
    TgtPc (P.X g) (P.W g) pin ci (τ.st k') y' := by
  have I := T.inv ci hs
  have ret' : ∀ i, k ≤ i → i < k' → τ.st i = movePc (τ.st k) c.pos.val → AtResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg ≠ 0 := fun i a b e => ret i a b (by rw [e]; rfl)
  have rt : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      (∃ f n, c.op = .CallFunc f n) → TgtPc (P.X g) (P.W g) pin ci (τ.st k') y' := by
    intro ops
    rcases rt_step S I (T.noErr ci hs) ops with ⟨kind, ws, hr⟩ | ⟨hr, ho⟩
    · obtain ⟨cal, hcal, hth⟩ := callee_of T ops nc
      by_cases nres : cal = .thunk .applyMfaPacked
      · obtain ⟨f, n, hop, hf⟩ := hth _ nres
        have e := c.eq
        rw [hop] at e
        obtain ⟨op, imm, args, roots, rfl⟩ := callFunc_bar e kind ws hr
        by_cases hob : op = mach_verify.segprod.B_CALL_BIF
        · obtain ⟨a1, k1, m, fn, ar1, h1, h2, -, h3, -, -, -, -, h4, -⟩ :=
            BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier (uniq f hf) (hr ▸ e) hob
          have e0 := c.eq
          rw [hr] at e0
          obtain ⟨-, -, hrA⟩ := AbsorbedOf.barrier_of_resOp (.inl ⟨f, n, uniq f hf, hop⟩) e0
          have hno3 : ∀ l, (P.W g).mf.ops.val[c.pos.val + 3]? ≠ some (.FrameExit l) := by
            have hrest := (I.ok _ _ S.call).pb.2.trans (one_op_ext c.eq).rest
            rcases hrA with hrA | hrA
            · obtain ⟨_, _, -, -, o3⟩ := resolver_ops (resolver_call_at_congr hrest hrA)
              intro l hfe; rw [o3] at hfe; cases hfe
            · obtain ⟨-, _, _, _, -, -, -, -, ⟨_, hcall⟩, -⟩ :=
                BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp
                  (BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr hrest hrA)
              intro l hfe; rw [hcall] at hfe; cases hfe
          exact tgtPc_resolver h0 hz hP T Sh hg A hrc hrh RO CL hlt hlen hin hB nB R hs ht S sf spR ctxR
            (.inl ⟨f, n, uniq f hf, hop⟩) hr ret' fun i e' rs f0 p0 =>
              RO.xret i (by omega) rs ⟨by rw [f0, p0, hcal, nres],
                a1, k1, m, fn, ar1, c.pos, p0.symm,
                f0 ▸ ((I.ok _ c S.call).pb.2.ri ▸ h1),
                f0 ▸ h2, h3, f0 ▸ h4⟩ (by
                  rintro ⟨q', hq', ht'⟩
                  rw [f0] at ht'
                  obtain ⟨_, _, -, -, hfe, -⟩ := MacroWindow.tail_ops ht'
                  have hq : q'.val = c.pos.val := by rw [← hq', p0]
                  exact hno3 _ (hq ▸ hfe))
        · exact tgtPc_resolver h0 hz hP T Sh hg A hrc hrh RO CL hlt hlen hin hB nB R hs ht S sf spR ctxR
            (.inl ⟨f, n, uniq f hf, hop⟩) hr ret' (xa (.inr ⟨f, n, uniq f hf, hop⟩))
      by_cases ham : ∃ n, c.op = .CallRt .ApplyMfa n
      · obtain ⟨n, hop⟩ := ham
        have e := c.eq
        rw [hop, hr] at e
        obtain ⟨-, -, -, _, args, roots, ho⟩ := one_op_applyMfa_step e
        cases ho
        exact tgtPc_resolver h0 hz hP T Sh hg A hrc hrh RO CL hlt hlen hin hB nB R hs ht S sf spR ctxR
          (.inr (.inl ⟨n, hop⟩)) hr ret' (xa (.inl ⟨n, .inl hop⟩))
      by_cases haf : ∃ n, c.op = .CallRt .ApplyFun n
      · obtain ⟨n, hop⟩ := haf
        have e := c.eq
        rw [hop, hr] at e
        obtain ⟨-, -, -, -, args, roots, ho⟩ := one_op_applyFun_step e
        cases ho
        exact tgtPc_resolver h0 hz hP T Sh hg A hrc hrh RO CL hlt hlen hin hB nB R hs ht S sf spR ctxR
          (.inr (.inr ⟨n, hop⟩)) hr ret' (xa (.inl ⟨n, .inr hop⟩))
      · refine tgtPc_row h0 hz RO.thunk T Sh CL hg hlt hin hB nB R hs ht S sf spR ctxR hr hcal (fun h => ?_)
          (next cal hcal)
        rcases h with h | h | h
        · exact nres h
        · subst h
          obtain ⟨op, hop, ho⟩ := ResolverOp.resOp_of_callee uniq hcal (.inr (.inl rfl))
          have hopc : P.prog.opAt g c.pos.val = some c.op := by simp [MachEv.Prog.opAt, T.code, c.atOp]
          cases hopc.symm.trans hop
          rcases ho with ⟨f, n, hf, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
          · rw [h] at hop
            simp [MachEv.AbiTable.calleeAt, hop, RO.thunk f hf] at hcal
          · exact ham ⟨n, h⟩
          · rw [h] at hop
            simp [MachEv.AbiTable.calleeAt, hop] at hcal
        · subst h
          obtain ⟨op, hop, ho⟩ := ResolverOp.resOp_of_callee uniq hcal (.inr (.inr rfl))
          have hopc : P.prog.opAt g c.pos.val = some c.op := by simp [MachEv.Prog.opAt, T.code, c.atOp]
          cases hopc.symm.trans hop
          rcases ho with ⟨f, n, hf, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
          · rw [h] at hop
            simp [MachEv.AbiTable.calleeAt, hop, RO.thunk f hf] at hcal
          · rw [h] at hop
            simp [MachEv.AbiTable.calleeAt, hop] at hcal
          · exact haf ⟨n, h⟩
    · exact tgtPc_tailResolver h0 hz hP T Sh hg RO.thunk CL hlt hin hB nB R hs ht S spR ctxR (tailRes_of hr ho)
        ret'
  rcases event_op I S.at_ (not_notEv S.plain) S.call with h | h | h | ⟨cond, l, ho⟩
  · exact rt (.inl h)
  · exact rt (.inr (.inl h))
  · exact rt (.inr (.inr h))
  · obtain ⟨sb, hst, h⟩ := jcc_event S I sf ho
    have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) :=
      (stub_at_congr (I.ok _ _ S.call).pb.2 l).symm.trans hst
    obtain ⟨at', p, back⟩ := stub cond l sb ho hst0
    rcases h with ⟨q, hr⟩ | ⟨hc', a', ha', hk'⟩
    · exact tgtPc_stubGoto T F.func ht hs S sf spR ctxR ho hst0 hr back at'
    · refine StubEdge.tgtPc_stubEdge F ht S.call spR ctxR ho hst0 hs S.at_ (fun e => ?_) hc' ha' hk' back at'
      have h := S.plain
      rw [e] at h
      exact h

end Run

end BeamcProofs.RouteB.Checker.EventTgt
