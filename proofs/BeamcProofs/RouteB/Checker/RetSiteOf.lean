import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.Raising

/-!
# The op after a checked call, as the producer reads it (N2, SEGPROD, P4)

`CutUnwind.RetSite` from the ops of the check and the producer's call table (`TableOf`):

* **the fold** (`not_stepAt_check`): the `Jcc Eq` of a check the producer reads as its call's (`CheckAt`: `CmpRI cret,
  k` after the call, `k` what the call signals an exception by, to the propagation block) has no step in any segment;
* **at a resolver** (`not_stepAt_resolver`, `UnwindPos.unwPos_resolver`'s `fold`), a tail call's or not;
* **the return point** (`retSite_of`): a call with a step whose check is such a one has a step at the check's `CmpRI`;
  `retSite_resolver`: so has the check after a resolver's `CallInd`, where the function it enters returns.

That every call which may raise has a check is no fact of these ops: the producer takes a call without one
(CALL-PROP-CHECK), so `CheckAt` is a premise here.

Named premise: `uniq`, only the packed resolver's id has its row.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.RetSiteOf

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.ArmsReach (Plain)
open BeamcProofs.CertCheck.BarStepOnce (shapeOk stepFwd_of_shape)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutUnwind (StepAt RetSite)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.ResolverTgt
open BeamcProofs.Sim

/-! ## The successor of a plain step -/

/-- **A plain step has a later successor** (`check_segment`'s rule 1). -/
def NextOk (s : opt_verify.seg.Segment) : Prop :=
  ∀ (i : Nat) (stp : SymStep), s.steps.val[i]? = some stp → Plain stp.kind →
    stp.next ≠ opt_verify.seg.NONE ∧ i < stp.next.val

theorem fwd_ne {t : U32} {i n : Usize} (h : opt_verify.seg.fwd t i n = ok true) : t ≠ opt_verify.seg.NONE := by
  unfold opt_verify.seg.fwd at h
  split at h
  · rename_i hne
    simpa using hne
  · cases Result.ok_injective h

theorem next_of_shape {i n : Usize} {li : U32} {ss : SymStep} {r : U8 × U32 × U32}
    (hs : opt_verify.seg.step_shape ss.kind = ok r) (h2 : shapeOk ss li i n r.1 r.2.1 r.2.2 = ok true)
    (hk : Plain ss.kind) : ss.next ≠ opt_verify.seg.NONE ∧ i.val < ss.next.val := by
  refine ⟨?_, (stepFwd_of_shape hs h2).1 (.inl hk)⟩
  have h3 : r = (2#u8, opt_verify.seg.NONE, opt_verify.seg.NONE) := by
    unfold opt_verify.seg.step_shape at hs
    revert hs
    cases hkk : ss.kind <;> simp_all [Plain] <;> intro hs <;> exact (Result.ok_injective hs).symm
  subst h3
  unfold shapeOk at h2
  rw [if_neg (by decide), if_neg (by decide)] at h2
  split at h2
  · exact fwd_ne h2
  · cases Result.ok_injective h2


set_option maxHeartbeats 1000000 in
/-- **`NextOk` of an accepted segment** (`check_segment`'s step loop, as `BarStepOnce.segFwd_of_check_segment`). -/
theorem nextOk_of_check_segment {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {s : opt_verify.seg.Segment}
    (h : opt_verify.seg.check_segment ar s = ok true) : NextOk s := by
  unfold opt_verify.seg.check_segment at h
  obtain ⟨listed, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok1, listed1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only at h
  obtain ⟨ok2, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok2 : ok2 = true := by
    by_contra hn
    have : ok2 = false := by simpa using hn
    subst this
    exact absurd (BeamcProofs.CertCheck.SegCheckSound.loop2_false h) (by simp)
  subst hok2
  unfold opt_verify.seg.check_segment_loop1 at hl
  have main : ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      (Plain stp.kind → stp.next ≠ opt_verify.seg.NONE ∧ j < stp.next.val) := by
    refine loop_success
      (fun (y : Bool × Usize) => opt_verify.seg.check_segment_loop1.body ar s.steps
        (alloc.vec.Vec.len s.steps) listed1 y.1 y.2)
      (fun y => y.1 = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), j < y.2.val →
        s.steps.val[j]? = some stp → (Plain stp.kind → stp.next ≠ opt_verify.seg.NONE ∧ j < stp.next.val))
      (fun b => b = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
        (Plain stp.kind → stp.next ≠ opt_verify.seg.NONE ∧ j < stp.next.val))
      ?_ ?_ (ok1, 0#usize) true (fun _ j _ hj => by simp at hj) hl rfl
    · rintro ⟨okb, i⟩ y' hy hb
      try dsimp only at hy hb ⊢
      unfold opt_verify.seg.check_segment_loop1.body at hb
      by_cases hi : i < alloc.vec.Vec.len s.steps
      · rw [if_pos hi] at hb
        by_cases hok : okb = true
        · rw [if_pos hok] at hb
          obtain ⟨li, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨ss, hss, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try simp only at hb
          obtain ⟨o2, ho2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o3, ho3, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨o4, ho4, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb
          simp only [ControlFlow.cont.injEq] at e
          subst e
          obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
          have hi2v : i2.val = i.val + 1 := by
            have := UScalar.add_equiv i 1#usize
            rw [hi2] at this; simp at this; omega
          intro ho4t j stp hj hjs
          simp only at ho4t hj
          subst ho4t
          rw [hi2v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hy hok j stp hj hjs
          · rw [List.getElem?_eq_getElem hlt] at hjs
            cases hjs
            have h3 : o3 = true := by
              by_contra hn; rw [if_neg hn] at ho4; exact hn (Result.ok_injective ho4)
            have h2 : o2 = true := by
              by_contra hn; rw [if_neg hn] at ho3; rw [← Result.ok_injective ho3] at h3
              exact hn h3
            subst h2
            exact next_of_shape hr ho2
        · rw [if_neg hok] at hb; cases Result.ok_injective hb
      · rw [if_neg hi] at hb; cases Result.ok_injective hb
    · rintro ⟨okb, i⟩ b hy hb
      try dsimp only at hy hb ⊢
      unfold opt_verify.seg.check_segment_loop1.body at hb
      by_cases hi : i < alloc.vec.Vec.len s.steps
      · rw [if_pos hi] at hb
        by_cases hok : okb = true
        · rw [if_pos hok] at hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          try simp only at hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases Result.ok_injective hb
        · rw [if_neg hok] at hb
          have e := Result.ok_injective hb
          simp only [ControlFlow.done.injEq] at e
          subst e
          intro ht; exact absurd ht hok
      · rw [if_neg hi] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro ht j stp hjs
        have hjl : j < s.steps.val.length := (List.getElem?_eq_some_iff.mp hjs).1
        have : ¬ i.val < (alloc.vec.Vec.len s.steps).val := hi
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
        exact hy ht j stp (by omega) hjs
  intro i stp hs
  exact main i stp hs

/-! ## The producer at a check -/

section Producer
variable {p p0 : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String}

theorem packed_ok : ∃ t, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok t := by
  unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED
  exact ⟨_, rfl⟩

/-- **A call that signals an exception by the non-value**: a compiled function's, `call_bif_direct`, `Send`. -/
theorem exc_nonValue {q : Usize} {op : beamc_core.mach.MachOp} (hat : mf.ops.val[q.val]? = some op)
    (h : (∃ f n, op = .CallFunc f n ∧ mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f) ∨
      ∃ n, op = .CallRt .Send n) :
    mach_verify.segprod.call_exc_value p mf q abi.TERM_THE_NON_VALUE = ok true := by
  obtain ⟨t, ht⟩ := packed_ok
  unfold mach_verify.segprod.call_exc_value
  rw [index_of hat]
  rcases h with ⟨f, n, rfl, nf⟩ | ⟨n, rfl⟩
  · have ne : f ≠ t := by
      rintro rfl
      exact nf ht
    simp [ht, ne]
  · simp

/-- `CheckAt` of such a call. -/
theorem checkAt_nonValue {q : Usize} {op : beamc_core.mach.MachOp} (hat : mf.ops.val[q.val]? = some op)
    (h : (∃ f n, op = .CallFunc f n ∧ mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f) ∨
      ∃ n, op = .CallRt .Send n)
    {imm : I32} {l : U32} (o1 : mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm))
    (hv : ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok abi.TERM_THE_NON_VALUE)
    (o2 : mf.ops.val[q.val + 2]? = some (.Jcc .Eq l)) (hb : mach_verify.segprod.prop_block p0 mf l = ok true) :
    CheckAt p0 mf q l :=
  ⟨hb, o2, imm, _, o1, hv, fun _ _ _ => exc_nonValue hat h⟩

/-- **A resolver's check**, a tail call's or not — or a packed resolver's cold trampoline. -/
theorem checkAt_resolver {q : Usize} {op : beamc_core.mach.MachOp} (ho : BeamcProofs.RouteB.E2.ResOp op)
    (hat : mf.ops.val[q.val]? = some op)
    (h : mach_verify.segprod.resolver_call_at p0 mf q = ok true ∨ mach_verify.segprod.tail_mfa_at p0 mf q = ok true) :
    ∃ l, CheckAt p0 mf q l ∨
      (mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧ mach_verify.segprod.resolver_tramp_at p0 mf q = ok true) := by
  obtain ⟨l, o1, o2, hb⟩ : ∃ l, mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret 0#i32) ∧
      mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧
      (mach_verify.segprod.prop_block p0 mf l = ok true ∨ mach_verify.segprod.resolver_tramp_at p0 mf q = ok true) := by
    rcases h with h | h
    · obtain ⟨l, _, o1, o2, -⟩ := resolver_ops h
      exact ⟨l, o1, o2, resolver_prop h o2⟩
    · obtain ⟨l, _, o1, o2, -⟩ := tail_ops h
      exact ⟨l, o1, o2, .inl (tail_prop h o2)⟩
  rcases hb with hprop | htr
  · exact ⟨l, .inl ⟨hprop, o2, 0#i32, 0#u64, o1, ⟨_, rfl, by rfl⟩, fun _ _ _ => ResolverOp.exc_resolver hat ho⟩⟩
  · exact ⟨l, .inr ⟨o2, htr⟩⟩

/-- `p_prop` from its two halves. -/
theorem p_prop_of {pos q : Usize} (hq : pos.val = q.val + 2) {k : U64} {l : U32}
    (hc : mach_verify.segprod.call_exc_value p mf q k = ok true)
    (hb : mach_verify.segprod.prop_block p mf l = ok true) : mach_verify.segprod.p_prop p mf pos k l = ok true := by
  have hs : pos - 2#usize = ok q := sub_of (by simpa using hq)
  unfold mach_verify.segprod.p_prop
  rw [if_neg (by scalar_tac), hs]
  simp [hc, hb]

set_option maxHeartbeats 2000000 in
/-- **A call at a check's `Jcc` is folded**: it pushes no step (`ResolverTgt.noStep_jcc` for any call's check). -/
theorem noStep_fold {q : Usize} {l : U32} (K : CheckAt p0 mf q l) (c : Call mf sigs atoms) (k : CallOk p0 c)
    (hp : c.pos.val = q.val + 2) : NoStep c (q.val + 3) := by
  obtain ⟨imm, v, o1, hv, exc⟩ := K.cmp
  have o2 := K.jcc
  have hop : c.op = .Jcc .Eq l := by
    have h := c.atOp
    rw [hp, o2] at h
    exact (Option.some.inj h).symm
  have hatc : mf.ops.val[c.pos.val]? = some (.Jcc .Eq l) := by rw [c.atOp, hop]
  have hb : mach_verify.segprod.prop_block c.pB mf l = ok true := by
    rw [propBlock_congr k.pb.2]
    exact K.prop
  have hx : mach_verify.segprod.call_exc_value c.pB mf q v = ok true :=
    exc c.pB k.pb.2.ri fun r n hi =>
      UScalar.eq_of_val_eq (k.ci.2 .Eq l q.val r n p0.ri.cret imm hatc hp hi o1)
  have e := c.eq
  rw [hop] at e
  rcases one_op_jcc_split e with ⟨hpA, -, -, -, -, -, -, ⟨-, hr⟩ | ⟨i1, i2, i3, -, -, -, -, -, h3, hr⟩⟩ | ⟨hj, -, -⟩
  · refine ⟨past_check_noStep hr, by rw [hpA], fun g h => ?_⟩
    rcases past_check_cases hr with ⟨-, g', h', hg⟩ | ⟨-, h'⟩ <;> rw [h] at h' <;> cases h'
    omega
  · have hi3 : i3.val = q.val + 3 := by
      have ha := UScalar.add_equiv c.pos 1#usize
      rw [h3] at ha; simp at ha; omega
    refine ⟨fun _ _ h => (by rw [hr] at h; cases h), by rw [hpA], fun g h => ?_⟩
    rw [hr] at h; cases h; exact hi3
  obtain ⟨o, ho⟩ : ∃ o, mach_verify.segprod.stub_at c.pB mf l = ok o := by
    have h := hj
    unfold mach_verify.segprod.jcc at h
    obtain ⟨o, h1, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨o, h1⟩
  obtain rfl := noStub_of_prop hb ho
  obtain ⟨tp, htp⟩ : ∃ tp, mach_verify.segprod.label_at c.pB l = ok tp := by
    have h := hj
    unfold mach_verify.segprod.jcc at h
    obtain ⟨o, ho', h⟩ := (bind_eq_ok _ _ _).mp h
    rw [ho] at ho'
    cases Result.ok_injective ho'
    dsimp only at h
    obtain ⟨tp, htp, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨tp, htp⟩
  obtain ⟨lp, hlp, hne, -⟩ := BeamcProofs.CertCheck.SegprodSound.prop_block_spec hb
  obtain rfl := label_at_of hlp htp
  have hget : mf.ops.val[c.pos.val - 1]? = some (.CmpRI c.pB.ri.cret imm) := by
    rw [show c.pos.val - 1 = q.val + 1 by omega, o1, k.pb.2.ri]
  obtain ⟨⟨g, hg⟩, hpA⟩ := jcc_fold hj ho htp hne (by omega) hget hv (p_prop_of hp hx hb)
  refine ⟨fun _ _ h => ?_, by rw [hpA], fun q h => ?_⟩
  · rw [hg] at h
    cases h
  · rw [h] at hj
    have := (BeamcProofs.CertCheck.SegprodSound.jcc_goto hj ho).1
    omega

/-! ## A call that hands back its barrier -/

/-- **A call that may raise and pushes nothing before its barrier**: `Send`, a runtime-table row, a compiled function's
or `call_bif_direct`. Not the packed resolver (its check is one more op of its macro step). -/
def CallOp (op : beamc_core.mach.MachOp) : Prop :=
  (∃ sym k, op = .CallRt sym k ∧ (sym = .Send ∨ BeamcProofs.RouteB.E2.RowSym sym)) ∨
    ∃ f n, op = .CallFunc f n ∧ mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f

/-- **Such a call hands its barrier back**, and pushed nothing itself. -/
theorem hands_barrier {W : SegCalls} {ci : Usize} {j : Nat} {c : Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c)
    (ne : NoErr (W.C ci)) (ops : CallOp c.op) :
    c.pA = c.pB ∧ ∃ op imm args roots ws, c.r = .Ok (.Step (.Barrier op imm args roots) ws) := by
  have ops' : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
      ∃ f n, c.op = .CallFunc f n := by
    rcases ops with ⟨sym, k, h, hs⟩ | ⟨f, n, h, -⟩
    · refine .inl ⟨sym, k, h, ?_⟩
      rintro rfl
      rcases hs with h | h
      · cases h
      · exact h
    · exact .inr (.inr ⟨f, n, h⟩)
  obtain ⟨kind, ws, hr⟩ : ∃ kind ws, c.r = .Ok (.Step kind ws) := by
    rcases EventTgt.rt_answer hc ne ops' with h | ⟨-, ho⟩
    · exact h
    · exfalso
      rcases ops with ⟨sym, _, h, hs⟩ | ⟨_, _, h, nf⟩ <;> rw [h] at ho
      · rcases ho.callRt with rfl | rfl <;> (rcases hs with h | h <;> first | cases h | exact h)
      · exact nf ho.callFunc
  have e := c.eq
  rw [hr] at e
  suffices h : c.pA = c.pB ∧ ∃ op imm args roots ws', (.Step kind ws : mach_verify.segprod.Op) =
      .Step (.Barrier op imm args roots) ws' by
    obtain ⟨h1, op, imm, args, roots, ws', h2⟩ := h
    exact ⟨h1, op, imm, args, roots, ws', by rw [hr, h2]⟩
  rcases ops with ⟨sym, k, hop, hs⟩ | ⟨f, n, hop, nf⟩
  · rw [hop] at e
    rcases hs with rfl | hs
    · obtain ⟨hp, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ := BeamcProofs.RouteB.E2.one_op_send e
      exact ⟨hp, _, _, _, _, _, ho⟩
    · obtain ⟨_, _, _, _, _, _, _, _, h⟩ :=
        BeamcProofs.RouteB.E2.rt_row_call_ok (BeamcProofs.RouteB.E2.one_op_callRt_row hs e).1
      rcases h with ⟨_, _, _, _, ⟨_, hp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ho⟩ |
        ⟨_, hp, _, _, _, _, _, _, _, _, _, _, hr, _, _, _, _, _, hq⟩⟩ | ⟨_, hp, ha⟩
      · exact ⟨hp, _, _, _, _, _, ho⟩
      · obtain ⟨_, _, _, ho⟩ := BeamcProofs.RouteB.E2.prim_row_call_bar hr hq
        exact ⟨hp, _, _, _, _, _, ho⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, ho⟩ :=
          BeamcProofs.RouteB.E2.arith_call_ok ha
        exact ⟨hp, _, _, _, _, _, ho⟩
  · rw [hop] at e
    by_cases direct : f.val < 4294967040
    · obtain ⟨hp, -, _, _, -, _, _, -, _, -, _, _, _, _, -, -, -, ho⟩ :=
        BeamcProofs.RouteB.E2.one_op_callFunc direct e
      exact ⟨hp, _, _, _, _, _, ho⟩
    obtain ⟨t1, ht1⟩ : ∃ t, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok t := by
      have h := e
      unfold mach_verify.segprod.one_op at h
      try dsimp only at h
      obtain ⟨t, ht, -⟩ := (bind_eq_ok _ _ _).mp h
      exact ⟨t, ht⟩
    by_cases n1 : f = t1
    · subst n1
      obtain ⟨hp, -, hb⟩ := BeamcProofs.RouteB.E2.one_op_callBifDirect ht1 e
      obtain ⟨_, _, -, -, _, _, _, -, -, _, _, -, -, _, _, _, _, -, -, -, ho⟩ :=
        BeamcProofs.RouteB.E2.call_bif_direct_ok hb
      exact ⟨hp, _, _, _, _, _, ho⟩
    obtain ⟨t2, ht2⟩ := packed_ok
    exact (one_op_native_absurd ht1 ht2 n1 (fun h => nf (by rw [h]; exact ht2)) (by omega) e).elim

/-- A step that is a barrier up to its links is plain. -/
theorem plain_of_same {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write} {a : SymStep}
    (h : Same (fresh (.Barrier op imm args roots) ws) a) : Plain a.kind := by
  have h := h.1
  generalize a.kind = k at h ⊢
  cases k <;> simp_all [skel, fresh, Plain]

end Producer

/-! ## The program's steps -/

variable {World : Type} {P : WProg World} {g : Nat}

/-- **An op at which every call pushes no step has none.** -/
theorem not_stepAt (T : TableOf P g) {pc m : Nat}
    (no : ∀ c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms, CallOk (P.W g).p0 c → c.pos.val = pc → NoStep c m) :
    ¬ StepAt P g pc := by
  rintro ⟨-, ci, hs, j, c, hj, hC, hpos, -⟩
  have I := T.inv ci hs
  obtain ⟨c', hc', o, -⟩ := I.get j _ (List.getElem?_eq_getElem hj)
  rw [hC] at hc'
  cases hc'
  have N := no c (I.ok _ _ hC) hpos
  cases o with
  | stepped hr _ _ _ => exact N.r _ _ hr
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    have := N.np
    omega

/-- **The producer goes over a check's `Jcc`** (the fold). -/
theorem not_stepAt_check (T : TableOf P g) {q : Usize} {l : U32} (K : CheckAt (P.W g).p0 (P.W g).mf q l) :
    ¬ StepAt P g (q.val + 2) :=
  not_stepAt T fun c k hp => noStep_fold K c k hp

/-- **It goes over a resolver's**, a tail call's or not (`fold` of `UnwindPos.unwPos_resolver`). -/
theorem not_stepAt_resolver {s : MachEv.State World} (T : TableOf P s.func)
    (uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked →
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (h : AtResolver P s) : ¬ StepAt P s.func (s.m.pc + 2) := by
  obtain ⟨⟨cal, hcal, hcr⟩, q, hq, shape⟩ := h
  obtain ⟨op, hop, ho⟩ := ResolverOp.resOp_of_callee uniq hcal hcr
  have hat : (P.W s.func).mf.ops.val[q.val]? = some op := by
    rw [← hop, hq]
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨l, K⟩ := checkAt_resolver ho hat shape
  rw [hq]
  rcases K with K | ⟨o2, htr⟩
  · exact not_stepAt_check T K
  · refine not_stepAt (m := q.val + 3) T fun c k hp => ?_
    have hop : c.op = .Jcc .Eq l := by
      have h := c.atOp
      rw [hp, o2] at h
      exact (Option.some.inj h).symm
    have htrc : mach_verify.segprod.resolver_tramp_at c.pB (P.W s.func).mf q = ok true := by
      rw [BeamcProofs.RouteB.Checker.AbsorbedOf.resolver_tramp_at_congr k.pb.2]
      exact htr
    have e := c.eq
    rw [hop] at e
    unfold mach_verify.segprod.one_op at e
    dsimp only at e
    obtain ⟨ba, -, e⟩ := (bind_eq_ok _ _ _).mp e
    cases ba with
    | true =>
      rw [if_pos rfl] at e
      obtain ⟨r1, hr, e⟩ := (bind_eq_ok _ _ _).mp e
      have ee := Result.ok_injective e
      simp only [Prod.mk.injEq] at ee
      obtain ⟨rfl, hpA, -⟩ := ee
      refine ⟨past_check_noStep hr, by rw [hpA], fun g h => ?_⟩
      rcases past_check_cases hr with ⟨-, g', h', hg⟩ | ⟨-, h'⟩ <;> rw [h] at h' <;> cases h'
      omega
    | false =>
      rw [if_neg Bool.false_ne_true] at e
      have hge : c.pos ≥ 2#usize := by change (2 : Nat) ≤ c.pos.val; omega
      rw [if_pos hge] at e
      obtain ⟨i1, hi1, e⟩ := (bind_eq_ok _ _ _).mp e
      have hi1v : i1.val = q.val + 1 := by
        have hs := UScalar.sub_equiv c.pos 1#usize
        rw [hi1] at hs; simp at hs; omega
      obtain ⟨b1, hb1, e⟩ := (bind_eq_ok _ _ _).mp e
      cases b1 with
      | true =>
        rw [if_pos rfl] at e
        obtain ⟨i2, hi2, e⟩ := (bind_eq_ok _ _ _).mp e
        have hi2eq : i2 = q := UScalar.eq_of_val_eq (by
          have hs := UScalar.sub_equiv c.pos 2#usize
          rw [hi2] at hs; simp at hs; omega)
        obtain ⟨b2, hb2, e⟩ := (bind_eq_ok _ _ _).mp e
        rw [hi2eq, htrc] at hb2
        cases Result.ok_injective hb2
        rw [if_pos rfl] at e
        obtain ⟨i3, h3, e⟩ := (bind_eq_ok _ _ _).mp e
        have ee := Result.ok_injective e
        simp only [Prod.mk.injEq] at ee
        obtain ⟨hr, hpA, -⟩ := ee
        have hi3 : i3.val = q.val + 3 := by
          have ha := UScalar.add_equiv c.pos 1#usize
          rw [h3] at ha; simp at ha; omega
        refine ⟨fun _ _ h => (by rw [← hr] at h; cases h), by rw [hpA], fun g h => ?_⟩
        rw [← hr] at h; cases h; exact hi3
      | false =>
        exfalso
        unfold mach_verify.segprod.resolver_tramp_at at htrc
        obtain ⟨ii, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        dsimp only at htrc
        by_cases hlen : ii ≥ alloc.vec.Vec.len (P.W s.func).mf.ops
        · rw [if_pos hlen] at htrc; cases Result.ok_injective htrc
        rw [if_neg hlen] at htrc
        obtain ⟨r0, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨mo, hmo, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨packed, hpk, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨i2', -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨mo1, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨cmp_ok, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨i3', -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        obtain ⟨mo2, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
        cases mo2 with
        | Jcc cc _ =>
          cases cc with
          | Eq =>
            obtain ⟨i4', -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
            obtain ⟨mo3, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
            obtain ⟨call_ok, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
            obtain ⟨i5', -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
            obtain ⟨mo4, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
            cases mo4 with
            | Label _ =>
              obtain ⟨i6', -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
              obtain ⟨mo5, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
              obtain ⟨chk_cmp, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
              obtain ⟨mo6, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
              obtain ⟨chk_jcc, -, htrc⟩ := (bind_eq_ok _ _ _).mp htrc
              cases packed with
              | false => rw [if_neg Bool.false_ne_true] at htrc; cases Result.ok_injective htrc
              | true =>
                cases mo with
                | CallFunc fn ar =>
                  obtain ⟨tk, htk, hpk⟩ := (bind_eq_ok _ _ _).mp hpk
                  have hfeq : fn = tk := by simpa using Result.ok_injective hpk
                  subst hfeq
                  obtain ⟨lt0, hmo_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
                  unfold mach_verify.segprod.after_packed_resolver at hb1
                  have hne0 : i1 ≠ 0#usize := by intro h0; rw [h0] at hi1v; simp at hi1v
                  rw [if_neg hne0] at hb1
                  obtain ⟨ii0, hii0, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  have hiieq : ii0 = q := UScalar.eq_of_val_eq (by
                    have hs := UScalar.sub_equiv i1 1#usize
                    rw [hii0] at hs; simp at hs; omega)
                  rw [hiieq] at hb1
                  obtain ⟨mo0, hmo0, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨lt0', hmo0_get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo0
                  have hmo_eq : mo0 = .CallFunc fn ar := hmo0_get.trans hmo_get.symm
                  subst hmo_eq
                  dsimp only at hb1
                  rw [htk, Std.bind_ok] at hb1
                  simp at hb1
                | _ => cases Result.ok_injective hpk
            | _ => cases Result.ok_injective htrc
          | _ => cases Result.ok_injective htrc
        | _ => cases Result.ok_injective htrc

set_option maxHeartbeats 1000000 in
/-- **After a call's barrier the walk is at the next op**, when that is a compare: the op before it is no resolver, so
the producer steps it. -/
theorem stepAt_after (T : TableOf P g) (hg : g < P.nfun) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    (nx : NextOk (P.X g).segs.val[ci.val]) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hj : j < (P.X g).segs.val[ci.val].steps.val.length) (hC : (P.W g).C ci j = some c) (ops : CallOp c.op) {reg : U8}
    {imm : I32} (cmp : (P.W g).mf.ops.val[c.pos.val + 1]? = some (.CmpRI reg imm)) :
    StepAt P g (c.pos.val + 1) := by
  have I := T.inv ci hs
  obtain ⟨len, _, _, _, _, _, hr⟩ := hands_barrier hC (T.noErr ci hs) ops
  have ha := List.getElem?_eq_getElem hj
  obtain ⟨c1, h1, o, lk, -⟩ := I.get j _ ha
  rw [hC] at h1
  cases h1
  obtain ⟨hjl, hk⟩ : j = c.pA.steps.val.length ∧ Plain ((P.X g).segs.val[ci.val].steps.val[j]).kind := by
    cases o with
    | stepped hr' hjl same _ =>
      rw [hr] at hr'
      cases hr'
      exact ⟨hjl, plain_of_same same⟩
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      rw [len] at this
      omega
  obtain ⟨ne, fwd⟩ := nx j _ ha hk
  obtain ⟨c', hc', fol⟩ := lk ne
  have ne' : c' ≠ c := by
    rintro rfl
    obtain ⟨c2, h2, o2, -⟩ := I.get _ _ (List.getElem?_eq_getElem (I.lt hc'))
    rw [hc'] at h2
    cases h2
    cases o2 with
    | stepped _ hj2 _ _ => omega
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      omega
  rcases fol with h | ⟨x, hx, ab, -⟩
  · exact absurd h.symm ne'
  unfold Call.exit at hx
  rw [hr] at hx
  cases hx
  have pos : c'.pos.val = c.pos.val + 1 := by
    generalize hy : c'.entry = y at ab
    generalize hz : (c.pos.val + 1, c.sp') = x at ab
    cases ab with
    | refl => exact congrArg Prod.fst (hy.trans hz.symm)
    | @goto c2 _ _ q hx' hr2 _ _ _ _ =>
      exfalso
      have hp : c2.pos.val = c.pos.val + 1 := congrArg Prod.fst (hx'.trans hz.symm)
      have hop : c2.op = .CmpRI reg imm := by
        have h := c2.atOp
        rw [hp, cmp] at h
        exact (Option.some.inj h).symm
      obtain ⟨q0, op0, hv, ho0, hat, -⟩ := cmpRI_resolver c2 hr2 hop
      rw [show q0.val = c.pos.val by omega, c.atOp] at hat
      obtain rfl := Option.some.inj hat
      rcases ops with ⟨sym, _, h, hs⟩ | ⟨_, _, h, nf⟩ <;> rw [h] at ho0
      · rcases ho0.callRt with rfl | rfl <;> (rcases hs with h | h <;> first | cases h | exact h)
      · exact nf ho0.callFunc
  refine ⟨hg, ci, hs, _, c', I.lt hc', hc', pos, fun l h => ?_⟩
  have h' := c'.atOp
  rw [pos, cmp] at h'
  rw [← Option.some.inj h'] at h
  cases h

/-- **The op after a checked call is a `RetSite`** (N2): the call has a step and a check the producer folds. -/
theorem retSite_of (T : TableOf P g) (hg : g < P.nfun)
    (nx : ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val]) {q : Usize} {l : U32}
    (K : CheckAt (P.W g).p0 (P.W g).mf q l) {op : beamc_core.mach.MachOp}
    (hat : (P.W g).mf.ops.val[q.val]? = some op) (ops : CallOp op) (st : StepAt P g q.val) :
    RetSite P g (q.val + 1) := by
  obtain ⟨-, ci, hs, j, c, hj, hC, hp, -⟩ := st
  have hop : c.op = op := by
    have h := c.atOp
    rw [hp, hat] at h
    exact (Option.some.inj h).symm
  obtain ⟨_, _, o1, -⟩ := K.cmp
  have h := stepAt_after T hg hs (nx ci hs) hj hC (by rw [hop]; exact ops) (by rw [hp]; exact o1)
  rw [hp] at h
  have at_ : P.prog.opAt g (q.val + 2) = (P.W g).mf.ops.val[q.val + 2]? := by
    simp [MachEv.Prog.opAt, T.code]
  exact ⟨Nat.succ_pos _, h, ⟨l, at_.trans K.jcc⟩, not_stepAt_check T K⟩

/-! ## After a resolver's `CallInd` -/

set_option maxHeartbeats 1000000 in
/-- **After a resolver's barrier the walk is at the op after its `CallInd`** (`stepAt_after` for `ResOp`), when that is
a compare: no call pushes a step at the resolver's three ops. -/
theorem stepAt_afterResolver (T : TableOf P g) (hg : g < P.nfun) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length) (nx : NextOk (P.X g).segs.val[ci.val]) {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hj : j < (P.X g).segs.val[ci.val].steps.val.length)
    (hC : (P.W g).C ci j = some c) (ho : BeamcProofs.RouteB.E2.ResOp c.op)
    (hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf c.pos = ok true) {reg : U8} {imm : I32}
    (cmp : (P.W g).mf.ops.val[c.pos.val + 4]? = some (.CmpRI reg imm)) : StepAt P g (c.pos.val + 4) := by
  have I := T.inv ci hs
  have ne := T.noErr ci hs
  obtain ⟨_, _, -, -, o3⟩ := resolver_ops hres
  -- the call hands its barrier back
  obtain ⟨op, imm0, args, roots, ws, hr⟩ : ∃ op imm args roots ws, c.r = .Ok
    (.Step (.Barrier op imm args roots) ws) := by
    have ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise) ∨ (∃ n, c.op = .GrowStack n) ∨
        ∃ f n, c.op = .CallFunc f n := by
      rcases ho with ⟨f, n, -, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
      · exact .inr (.inr ⟨f, n, h⟩)
      · exact .inl ⟨_, n, h, nofun⟩
      · exact .inl ⟨_, n, h, nofun⟩
    rcases EventTgt.rt_answer hC ne ops with ⟨kind, ws, hr⟩ | ⟨hr, ho'⟩
    · have e := c.eq
      rcases ho with ⟨f, n, -, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩
      · rw [hop] at e
        obtain ⟨op, imm, args, roots, rfl⟩ := callFunc_bar e kind ws hr
        exact ⟨op, imm, args, roots, ws, hr⟩
      · rw [hop, hr] at e
        obtain ⟨-, -, -, -, args, roots, h⟩ := one_op_applyMfa_step e
        exact ⟨_, _, args, roots, ws, hr.trans (congrArg _ h)⟩
      · rw [hop, hr] at e
        obtain ⟨-, -, -, -, args, roots, h⟩ := one_op_applyFun_step e
        exact ⟨_, _, args, roots, ws, hr.trans (congrArg _ h)⟩
    · exfalso
      obtain ⟨_, _, -, -, o3', -⟩ := tail_ops (tailRes_mfa (EventTgt.tailRes_of hr ho'))
      cases o3.symm.trans o3'
  have e := c.eq
  rw [hr] at e
  obtain ⟨len, -, -⟩ := AbsorbedOf.barrier_of_resOp ho e
  have ha := List.getElem?_eq_getElem hj
  obtain ⟨c1, h1, o, lk, -⟩ := I.get j _ ha
  rw [hC] at h1
  cases h1
  obtain ⟨hjl, hk⟩ : j = c.pA.steps.val.length ∧ Plain ((P.X g).segs.val[ci.val].steps.val[j]).kind := by
    cases o with
    | stepped hr' hjl same _ =>
      rw [hr] at hr'
      cases hr'
      exact ⟨hjl, plain_of_same same⟩
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      rw [len] at this
      omega
  obtain ⟨ne1, fwd⟩ := nx j _ ha hk
  obtain ⟨c', hc', fol⟩ := lk ne1
  have ne' : c' ≠ c := by
    rintro rfl
    obtain ⟨c2, h2, o2, -⟩ := I.get _ _ (List.getElem?_eq_getElem (I.lt hc'))
    rw [hc'] at h2
    cases h2
    cases o2 with
    | stepped _ hj2 _ _ => omega
    | inCall lo hb _ _ =>
      have := (List.getElem?_eq_some_iff.mp hb).1
      omega
  rcases fol with h | ⟨x, hx, ab, -⟩
  · exact absurd h.symm ne'
  unfold Call.exit at hx
  rw [hr] at hx
  cases hx
  have ab := (absorb_resolver ho c.atOp hres I hc' ab).1
  have pos : c'.pos.val = c.pos.val + 4 := by
    generalize hy : c'.entry = y at ab
    generalize hz : (c.pos.val + 4, c.sp') = x at ab
    cases ab with
    | refl => exact congrArg Prod.fst (hy.trans hz.symm)
    | @goto c2 _ _ q hx' hr2 _ _ _ _ =>
      exfalso
      have hp : c2.pos.val = c.pos.val + 4 := congrArg Prod.fst (hx'.trans hz.symm)
      have hop : c2.op = .CmpRI reg imm := by
        have h := c2.atOp
        rw [hp, cmp] at h
        exact (Option.some.inj h).symm
      obtain ⟨q0, op0, hv, ho0, hat, -⟩ := cmpRI_resolver c2 hr2 hop
      rw [show q0.val = c.pos.val + 3 by omega, o3] at hat
      obtain rfl := Option.some.inj hat
      rcases ho0 with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  refine ⟨hg, ci, hs, _, c', I.lt hc', hc', pos, fun l h => ?_⟩
  have h' := c'.atOp
  rw [pos, cmp] at h'
  rw [← Option.some.inj h'] at h
  cases h

/-- **The op after a resolver's `CallInd` is a `RetSite`**: what the function an export's address enters returns to.
`K`: the `CallInd`'s own check. -/
theorem retSite_resolver (T : TableOf P g) (hg : g < P.nfun)
    (nx : ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val]) {q q3 : Usize}
    {l : U32} (hq : q3.val = q.val + 3) (K : CheckAt (P.W g).p0 (P.W g).mf q3 l) {op : beamc_core.mach.MachOp}
    (hat : (P.W g).mf.ops.val[q.val]? = some op) (ho : BeamcProofs.RouteB.E2.ResOp op)
    (hres : mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf q = ok true) (st : StepAt P g q.val) :
    RetSite P g (q.val + 4) := by
  obtain ⟨-, ci, hs, j, c, hj, hC, hp, -⟩ := st
  obtain rfl : c.pos = q := UScalar.eq_of_val_eq hp
  obtain rfl : c.op = op := Option.some.inj (c.atOp.symm.trans hat)
  obtain ⟨_, _, o1, -⟩ := K.cmp
  rw [show q3.val + 1 = c.pos.val + 4 by omega] at o1
  have h := stepAt_afterResolver T hg hs (nx ci hs) hj hC ho hres o1
  have at_ : P.prog.opAt g (c.pos.val + 4 + 1) = (P.W g).mf.ops.val[c.pos.val + 4 + 1]? := by
    simp [MachEv.Prog.opAt, T.code]
  have n := not_stepAt_check T K
  have o2 := K.jcc
  rw [show q3.val + 2 = c.pos.val + 4 + 1 by omega] at n o2
  exact ⟨Nat.succ_pos _, h, ⟨l, at_.trans o2⟩, n⟩

end BeamcProofs.RouteB.Checker.RetSiteOf
