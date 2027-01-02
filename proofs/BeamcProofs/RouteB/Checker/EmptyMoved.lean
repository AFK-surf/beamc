import BeamcProofs.RouteB.Checker.AbsorbedOf
import BeamcProofs.RouteB.Checker.EmptySteps
import BeamcProofs.CertCheck.JccSteps
import BeamcProofs.CertCheck.CutEndLabel

/-!
# Past a boundary's empty steps the walk is not at the cut's own step (EMPTY-STEPS, `moved` and `notEdge`; LV)

`WalkPos.BoundaryOwes`' last two premises on the walk: at `(k, E k)` the walk's current step is neither the call of
the cut `Label` the machine is at, nor a `Jcc`'s `End Edge` to it. Both say the machine is at a cut point; there the
activation's traversal starts at `k` itself (`WRun.ATrav.shape`), after the arriving path's step (`arr`), so the walk
has taken `lead k` steps of its path (`trav_start`):

* none: it is at the path's first step, whose call is not the cut's `Label` (`FnFacts.start`) and whose step is no
  `End Edge`, for the call pushes one before it (`JccSteps.jcc_end`);
* one: the first step is the `Float` of a call with an empty step first (`LeadOp`, reached over the absorbed ops,
  `RunPos.reach_upto`), so the walk is still in that call (`SegprodTrace.Inv.stay`): no `Label`, and at its `Gc`.

Named premise: `stubB` (T6: no boundary at a cut is inside a cold stub).
-/

namespace BeamcProofs.RouteB.Checker.EmptyMoved

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.NoTrapRun
open BeamcProofs.RouteB.Checker.WalkReach
open BeamcProofs.RouteB.Checker.RunPos (OnGoto reach_upto)
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The producer's side: a call with an empty step first -/

section Producer

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
variable {p0 : mach_verify.segprod.Prod}

/-- A call that pushes a `Float` before its `Gc`. -/
def LeadCall (c : Call mf sigs atoms) : Prop :=
  (∃ n, c.op = .GrowStack n) ∨ (∃ n, c.op = .CallRt .Yield n) ∨ (∃ n, c.op = .CallRt .GcAlloc n) ∨
    ∃ cond l sb, c.op = .Jcc cond l ∧ mach_verify.segprod.stub_at c.pB mf l = ok (some sb)

theorem LeadCall.not_label {c : Call mf sigs atoms} (h : LeadCall c) : ∀ l, c.op ≠ .Label l := by
  intro l hl
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (rw [hl] at h; cases h)

/-- **The first step such a call pushes is a `Float`**, with a later step of the call after it; when the call ended the
walk, that step is no `End`. -/
theorem LeadCall.float {c : Call mf sigs atoms} (h : LeadCall c) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o) :
    ∃ st, c.pA.steps.val[c.pB.steps.val.length]? = some st ∧ st.kind = .Float ∧ Inner c c.pB.steps.val.length ∧
      (o = .Done → ∃ sg, c.pA.steps.val[st.next.val]? = some sg ∧ sg.kind ≠ .End) := by
  have rt : (∃ sp roots lv room ws, o = .Step (.Gc sp roots lv room) ws) →
      (∃ keep, mach_verify.segprod.push_rt_clobbers c.pB c.first c.prev keep =
        ok (.Ok (), c.pA, c.first', c.prev')) →
      ∃ st, c.pA.steps.val[c.pB.steps.val.length]? = some st ∧ st.kind = .Float ∧
        Inner c c.pB.steps.val.length ∧
        (o = .Done → ∃ sg, c.pA.steps.val[st.next.val]? = some sg ∧ sg.kind ≠ .End) := by
    rintro ⟨_, _, _, _, ws, rfl⟩ ⟨keep, hp⟩
    obtain ⟨hv, -, st, hst, hk⟩ := BeamcProofs.RouteB.E2.push_rt_clobbers_ok hp
    rw [hv] at hst
    refine ⟨st, hst, hk, ?_, fun h => by cases h⟩
    have hlt := (List.getElem?_eq_some_iff.mp hst).1
    rcases Nat.lt_or_ge (c.pB.steps.val.length + 1) c.pA.steps.val.length with h | h
    · exact .inl h
    · exact .inr ⟨by omega, _, _, hr⟩
  have e := c.eq
  rcases h with ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨n, hop⟩ | ⟨cond, l, sb, hop, hst⟩
  · rw [hr, hop] at e
    obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_growStack_pair e
    exact rt ⟨_, _, _, _, _, ho⟩ hp
  · rw [hr, hop] at e
    obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_yield_pair e
    exact rt ⟨_, _, _, _, _, ho⟩ hp
  · rw [hr, hop] at e
    obtain ⟨⟨roots, ho⟩, hp⟩ := BeamcProofs.RouteB.E2.one_op_gcAlloc_pair e
    exact rt ⟨_, _, _, _, _, ho⟩ hp
  · rw [hr, hop] at e
    obtain ⟨h1, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_stub hst (by rw [c.atOp, hop]) (by simp) e
    obtain ⟨q, hq, ⟨st, hs, hk, hn⟩, sg, hsg, _, _, _, _, hkg⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc hst h1
    rw [hq] at hs
    refine ⟨st, hs, hk, .inl ?_, fun _ => ⟨sg, by rw [hn]; exact hsg, by rw [hkg]; simp⟩⟩
    have h1 := (List.getElem?_eq_some_iff.mp hs).1
    by_contra hc
    -- both steps would be the call's one step
    have hlt := (List.getElem?_eq_some_iff.mp hsg).1
    have hne : c.prev'.val ≠ c.pB.steps.val.length := by
      intro he
      rw [he, hs] at hsg
      cases hsg
      rw [hk] at hkg
      cases hkg
    have old : c.prev'.val < c.pB.steps.val.length := by omega
    -- a stub's `Gc` is pushed after its `Float`
    have sh := BeamcProofs.CertCheck.JccSteps.call_shape c hop
    have hlen : c.pB.steps.val.length + 1 = c.pA.steps.val.length := by omega
    rcases sh with ⟨-, -, hx⟩ | ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨h2, -⟩ | ⟨_, -, -, hks⟩⟩
    · obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨⟨_, h2⟩, -⟩⟩ := hx.1 ⟨_, hst⟩
      · have := congrArg List.length k1
        simp [BeamcProofs.CertCheck.JccSteps.kinds_length] at this
        omega
      · rw [hr] at h2; cases h2
    · rw [hst] at h2; cases Result.ok_injective h2
    · obtain ⟨_, _, _, _, rfl⟩ := hks
      have := congrArg List.length k1; simp [BeamcProofs.CertCheck.JccSteps.kinds_length] at this; omega

/-- **Such a call pushes no `Branch`** when it is a `Jcc`: its label is a cold stub's. -/
theorem LeadCall.no_branch {c : Call mf sigs atoms} (h : LeadCall c) {cond : beamc_core.mach.Cond} {l : U32}
    (hop : c.op = .Jcc cond l) {j : Nat} (lo : c.pB.steps.val.length ≤ j) {b : SymStep}
    (hb : c.pA.steps.val[j]? = some b) : ∀ cd t e, b.kind ≠ .Branch cd t e := by
  intro cd t e hk
  have hst : ∃ sb, mach_verify.segprod.stub_at c.pB mf l = ok (some sb) := by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, sb, h, hs⟩ <;> rw [hop] at h <;> cases h
    exact ⟨sb, hs⟩
  have hkj : (BeamcProofs.CertCheck.JccSteps.kinds c.pA)[j]? = some (.Branch cd t e) := by
    unfold BeamcProofs.CertCheck.JccSteps.kinds
    rw [List.getElem?_map, hb, Option.map_some, hk]
  have lo' : (BeamcProofs.CertCheck.JccSteps.kinds c.pB).length ≤ j := by
    rw [BeamcProofs.CertCheck.JccSteps.kinds_length]; exact lo
  have key : ∀ ks, BeamcProofs.CertCheck.JccSteps.kinds c.pA = BeamcProofs.CertCheck.JccSteps.kinds c.pB ++ ks →
      opt_verify.seg.StepKind.Branch cd t e ∈ ks := by
    intro ks k1
    rw [k1, List.getElem?_append_right lo'] at hkj
    exact List.mem_of_getElem? hkj
  rcases BeamcProofs.CertCheck.JccSteps.call_shape c hop with
    ⟨-, -, hx⟩ | ⟨-, l', ks, ⟨_, _, ⟨k1, -⟩, -⟩, ⟨h2, -⟩ | ⟨_, -, -, _, _, _, _, rfl⟩⟩
  · obtain ⟨ks, k1, ⟨_, _, _, _, rfl⟩ | ⟨-, rfl | rfl⟩⟩ := hx.1 hst <;> have := key _ k1 <;> simp at this
  · obtain ⟨_, hs⟩ := hst
    rw [hs] at h2
    cases Result.ok_injective h2
  · have := key _ k1; simp at this

/-- **A call the walk absorbs has no empty step.** -/
theorem LeadCall.not_goto {c : Call mf sigs atoms} (h : LeadCall c) {q : Usize} (hr : c.r = .Ok (.Goto q))
    (np : c.pA.steps.val.length = c.pB.steps.val.length) : False := by
  obtain ⟨st, hs, -⟩ := h.float hr
  have := (List.getElem?_eq_some_iff.mp hs).1
  omega

/-- **After the first step of such a call the walk is still in it**, and at no `End` it pushed. -/
theorem LeadCall.next {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C)
    {c0 c : Call mf sigs atoms} (h : LeadCall c0) (h0 : C 0 = some c0) {a : SymStep} (ha : steps[0]? = some a)
    (hc : C a.next.val = some c) :
    c = c0 ∧ (c0.r = .Ok .Done → ∀ b, c0.pA.steps.val[a.next.val]? = some b → b.kind ≠ .End) := by
  have hne : a.next ≠ opt_verify.seg.NONE := by
    intro he
    rw [he] at hc
    have := I.lt hc
    have := I.cap
    omega
  obtain ⟨c1, hc1, o, lk, -⟩ := I.get 0 a ha
  rw [h0] at hc1
  cases hc1
  cases hr : c0.r with
  | Err e =>
    obtain ⟨c2, hc2, f⟩ := lk hne
    rw [hc] at hc2
    cases hc2
    refine ⟨?_, fun h => by cases h⟩
    rcases f with f | ⟨_, hx, -⟩
    · exact f.symm
    · unfold Call.exit at hx
      rw [hr] at hx
      cases hx
  | Ok o' =>
    obtain ⟨st, hs, hk, hin, hd⟩ := h.float hr
    have hlt := (List.getElem?_eq_some_iff.mp hs).1
    cases o with
    | stepped _ hj _ _ => omega
    | @inCall lo b hb same _ =>
      have hz : c0.pB.steps.val.length = 0 := by omega
      rw [hz] at hs hin
      rw [hs] at hb
      cases hb
      have hka : a.kind = .Float := by
        have h1 := same.1
        rw [hk] at h1
        generalize a.kind = k at h1
        cases k <;> simp_all [skel]
      obtain ⟨h1, h2⟩ := I.stay 0 a c0 ha h0 hin (.inl hka) hne
      rw [hc] at h1
      refine ⟨Option.some.inj h1, fun hdone b hb => ?_⟩
      cases hdone
      obtain ⟨sg, hsg, hn⟩ := hd rfl
      rw [h2 (fun _ _ h => by rw [hr] at h; cases h) st hs, hsg] at hb
      cases hb
      exact hn

/-- **Nor does it leave its first step by an arm to another call** (a call that failed after some steps). -/
theorem LeadCall.arm {steps : List SymStep} {ar : XA} {C : Nat → Option (Call mf sigs atoms)}
    (I : Inv mf sigs atoms p0 steps ar C)
    {c0 c : Call mf sigs atoms} (h : LeadCall c0) (h0 : C 0 = some c0) {a : SymStep} (ha : steps[0]? = some a)
    {cd t e : U32} (hk : a.kind = .Branch cd t e) {n : Nat} (hn : n = t.val ∨ n = e.val) (hc : C n = some c) :
    c = c0 ∧ c0.r ≠ .Ok .Done := by
  have ne : ∀ v : U32, C v.val = some c → v ≠ opt_verify.seg.NONE := by
    rintro v hv rfl
    have := I.lt hv
    have := I.cap
    omega
  obtain ⟨c1, hc1, o, -, lk⟩ := I.get 0 a ha
  rw [h0] at hc1
  cases hc1
  obtain ⟨lt, le⟩ := lk _ _ _ hk
  have af : ∃ th, ArmFollows p0 c0 th c := by
    rcases hn with rfl | rfl
    · obtain ⟨c2, hc2, f⟩ := lt (ne _ hc)
      rw [hc] at hc2; cases hc2; exact ⟨_, f⟩
    · obtain ⟨c2, hc2, f⟩ := le (ne _ hc)
      rw [hc] at hc2; cases hc2; exact ⟨_, f⟩
  have hd : c0.r ≠ .Ok .Done := by
    intro hr
    obtain ⟨st, hs, hks, -⟩ := h.float hr
    have hlt := (List.getElem?_eq_some_iff.mp hs).1
    cases o with
    | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
    | @inCall lo b hb same _ =>
      rw [show c0.pB.steps.val.length = 0 by omega, hb] at hs
      cases hs
      have h1 := same.1
      rw [hks, hk] at h1
      simp [skel] at h1
  refine ⟨?_, hd⟩
  obtain ⟨th, ⟨-, f⟩ | ⟨x, hx, -⟩⟩ := af
  · exact f.symm
  · exfalso
    obtain ⟨cond, l, hop⟩ : ∃ cond l, c0.op = .Jcc cond l := by
      unfold Call.armExit at hx
      split at hx
      · exact ⟨_, _, by assumption⟩
      · cases hx
    cases o with
    | stepped hr' hj _ _ =>
      obtain ⟨st, hs, -⟩ := h.float hr'
      have hlt := (List.getElem?_eq_some_iff.mp hs).1
      omega
    | @inCall lo b hb same _ =>
      have h1 := same.1
      rw [hk] at h1
      have nb := h.no_branch hop lo hb
      generalize b.kind = k at h1 nb
      cases k with
      | Branch x y z => exact nb _ _ _ rfl
      | _ => simp [skel] at h1

end Producer

/-! ## The traversal's start -/

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- **At its start's boundary a traversal has taken only empty steps**, after the arriving path's. -/
theorem trav_start {R : WRun P mabi} (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hC : ∀ x, R.Cut x → x.2 = arr P R.T.st x.1) {k0 i : Nat} {x : Nat × Nat} (h : R.ATrav k0 i x) :
    x.1 = k0 → arr P R.T.st k0 + i = x.2 := by
  induction h with
  | start h1 hc _ =>
    intro _
    rw [hC _ hc, h1]
    rfl
  | @hop i x x' evs h hs _ _ ih =>
    intro hx
    rcases hs with ⟨-, rfl, -, -⟩ | ⟨-, -, hlt, -⟩
    · have := ih hx
      show _ = x.2 + 1
      omega
    · obtain ⟨-, _, -, h1 | h1⟩ := h.shape hCB <;> omega
  | @call i x kr h hr _ ih =>
    intro hx
    have hlt := hr.2.1
    simp only at hx
    obtain ⟨-, _, -, h1 | h1⟩ := h.shape hCB <;> omega

/-- **At a cut point the traversal starts there**, and has taken its path's `lead` steps past the empty ones. -/
theorem at_start {R : WRun P mabi} (hB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st)
    (hE : R.E = E P R.T.st R.T.len) {k k0 i : Nat} (hk : Cut P R.T.st k) (h : R.ATrav k0 i (k, R.E k)) :
    k0 = k ∧ i = lead P R.T.st R.T.len k := by
  have hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1 := by
    intro x hx
    rw [hC] at hx
    rw [hB, hE]
    exact cutB x hx
  have hC' : ∀ x, R.Cut x → x.2 = arr P R.T.st x.1 := fun x hx => by rw [hC] at hx; exact hx.2
  have e : k = k0 := by
    obtain ⟨-, _, -, ⟨h1, -⟩ | ⟨-, -, h1⟩⟩ := h.shape hCB
    · exact h1
    · refine absurd ?_ (h1 (arr P R.T.st k) ?_)
      · rw [hC]; exact ⟨hk, rfl⟩
      · show _ ≤ R.E k
        rw [hE]; exact Nat.le_add_right _ _
  subst e
  refine ⟨rfl, ?_⟩
  have := trav_start hCB hC' h rfl
  simp only [hE, E] at this
  omega

/-! ## The walk's step on the trace -/

/-- The trace of an arm run starts with its step. -/
theorem armRun_head {s : opt_verify.seg.Segment} {n : Nat} {arms : List U32} {tr : List (Nat × Nat)}
    (h : ArmRun s n arms tr) : ∃ ch, tr[0]? = some (n, ch) := by
  cases h <;> exact ⟨_, rfl⟩

/-- **A running walk state is at its trace's step**, or past the segment. -/
theorem step_of_trace {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {tr : List (Nat × Nat)} (hT : TgtAt X pi ci ar0 w0 i y psT lits)
    (ht : PathTrace X pi ci tr) (hr : y.2.2.2.2 = true) :
    (∃ ch, tr[i]? = some (y.2.2.1.step.val, ch)) ∨ y.2.2.1.step.val = opt_verify.seg.NONE.val := by
  obtain ⟨hpc, hpx, hs, w1, ar3, st, stM, env, rd, ar4, br, bf, trm, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, -, -, -, -, -, -, -, w⟩ := hT
  obtain ⟨hpc', hs', r⟩ := ht
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  rcases (BeamcProofs.CertCheck.CutEndLabel.runInv_walk w rfl c0).1 hr with h | h
  · obtain ⟨ch, h⟩ := armRun_head h
    rw [List.getElem?_drop, Nat.add_zero] at h
    exact .inl ⟨ch, h⟩
  · right
    rw [h]
    simp only [ssa_sym.sym.NONE, opt_verify.seg.NONE]

/-- **The first step of a path is step 0.** -/
theorem trace_zero {X : CutCtx World} {pi ci : Usize} {tr : List (Nat × Nat)} (ht : PathTrace X pi ci tr) :
    ∃ ch, tr[0]? = some (0, ch) := by
  obtain ⟨_, _, r⟩ := ht
  exact armRun_head r

/-- **The step after a path's first step is one it links to.** -/
theorem trace_one {X : CutCtx World} {pi ci : Usize} (hs : ci.val < X.segs.val.length) {tr : List (Nat × Nat)}
    (ht : PathTrace X pi ci tr) {a : SymStep} (ha : X.segs.val[ci.val].steps.val[0]? = some a)
    {n ch : Nat} (h1 : tr[1]? = some (n, ch)) :
    n = a.next.val ∨ ∃ c t e, a.kind = .Branch c t e ∧ (n = t.val ∨ n = e.val) := by
  obtain ⟨_, _, r⟩ := ht
  have key : ∀ {stp : SymStep} {rest t}, X.segs.val[ci.val].steps.val[0]? = some stp →
      ArmRun X.segs.val[ci.val] stp.next.val rest t → t[0]? = some (n, ch) → n = a.next.val := by
    intro stp rest t h r h1
    rw [ha] at h
    cases h
    obtain ⟨ch', h2⟩ := armRun_head r
    rw [h1] at h2
    cases h2
    rfl
  generalize (X.cert.cut.paths.val[pi.val]).g_arms.val = arms at r
  cases r with
  | stop _ _ => simp at h1
  | fail _ _ _ => simp at h1
  | pass h _ _ r => exact .inl (key h r (by simpa using h1))
  | float h _ _ r => exact .inl (key h r (by simpa using h1))
  | plain h _ r => exact .inl (key h r (by simpa using h1))
  | branch h hb _ r =>
    rw [ha] at h
    cases h
    obtain ⟨ch', h2⟩ := armRun_head r
    have h1' := h1
    simp only [List.getElem?_cons_succ] at h1'
    rw [h1'] at h2
    refine .inr ⟨_, _, _, hb, ?_⟩
    have e := congrArg Prod.fst (Option.some.inj h2)
    dsimp only at e
    split at e
    · exact .inl e
    · exact .inr e

/-! ## The call of the first step -/

/-- An op with an empty step first, at a call's position. -/
theorem leadCall_of {g : Nat} (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) {s : MachEv.State World}
    (h : LeadOp P s) (hf : s.func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hp : s.m.pc = c.pos.val) (ok' : CallOk (P.W g).p0 c) : LeadCall c := by
  subst hf
  have hop : opOf P s = some c.op := call_opAt c code hp
  rcases h with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨sb, cond, l, h, hs⟩ <;> rw [hop] at h
  · exact .inl ⟨n, Option.some.inj h⟩
  · exact .inr (.inl ⟨n, Option.some.inj h⟩)
  · exact .inr (.inr (.inl ⟨n, Option.some.inj h⟩))
  · exact .inr (.inr (.inr ⟨cond, l, sb, Option.some.inj h, by rw [stub_at_congr ok'.pb.2]; exact hs⟩))

/-- **Where the next call has an empty step first, it is the call of the path's first step.** -/
theorem lead_first (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {st : Nat → MachEv.State World} {len : Option Nat}
    (abs : ∀ g, g < P.nfun → ∀ i, InLen len (i + 1) →
      ¬ B P st (i + 1) → AbsorbedAt P st g i)
    (hnd : ∀ i, InLen len (i + 1) → AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen len (i + 8) → HandlerJump P (st (i + 8))) ∧
      ∀ m, InLen len m → i < m → m ≤ i + 8 → ¬ LeadOp P (st m))
    (htr : ∀ i, InLen len (i + 1) → WalkReach.TrampolineJump P (st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (st i0) ∧ (st (i0 + 1)).m.regs P.arch.retReg = 0)
    {g k : Nat} (hg : g < P.nfun) (hf : (st k).func = g) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length)
    (I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
      ((P.W g).C ci)) (hp : (st k).m.pc = cutPc (P.X g) ci.val) (hl : Leads P st len k) :
    ∃ c0, (P.W g).C ci 0 = some c0 ∧ LeadCall c0 := by
  have F := fn g hg
  obtain ⟨b, c0, -, h0, ha, nl⟩ := F.start ci hs
  obtain ⟨-, j, hkj, hin, no, hst, hw, hop⟩ := hl
  refine ⟨c0, h0, ?_⟩
  rcases RunPos.reach_upto (k0 := k) F.code (fun i h1 h2 => abs g hg i (hin.le h2) (no (i + 1) (by omega) h2)) ha k
    (Nat.le_refl k) hkj hf hp with
    ⟨hfn, ca, q, hpc, hr, np, ok'⟩ | ⟨i, hki, hij, ⟨hfi, hpi⟩ | ⟨hlt, hu⟩⟩
  · exact ((leadCall_of hfn hop rfl hpc ok').not_goto hr np).elim
  · rcases Nat.lt_or_ge i j with hlt | hge
    · exfalso
      by_cases hlab : ∃ l, c0.op = .Label l
      · obtain ⟨l, hlab⟩ := hlab
        have hne : i ≠ k := by
          rintro rfl
          exact nl l hlab (hpi.symm.trans hp)
        by_cases hin' : InStub P st i
        · exact hst (stub_stays hin' hki hij no)
        · obtain ⟨e, he, hpe⟩ := F.cutLabel ci hs _ c0 l h0 hlab
          refine no i (by omega) hij (.inl ⟨?_, hin'⟩)
          unfold AtCut
          rw [hfi]
          exact ⟨hg, e, he, hpi.trans hpe⟩
      · have hprod : Produced P (st i) := by
          unfold Produced
          rw [hfi]
          exact ⟨hg, ci, hs, _, c0, I.lt h0, h0, hpi.symm, fun l hl' => hlab ⟨l, hl'⟩⟩
        by_cases h1 : InStub P st (i + 1)
        · exact hst (stub_stays h1 (by omega) hlt no)
        · by_cases h2 : InWindow P st (i + 1)
          · exact hw (window_stays h2 (by omega) hlt no)
          · by_cases h3 : AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0
            · exfalso
              obtain ⟨-, hnl⟩ := hnd i (hin.le (by omega)) h3.1 h3.2
              rcases Nat.lt_or_ge j (i + 6) with hlt6 | hge6
              · exact hnl j hin (by omega) (by omega) hop
              · exact no (i + 6) (by omega) (by omega) (b_of_handlerChk h3.1 h3.2)
            · by_cases h4 : HandlerJump P (st (i + 1))
              · exfalso
                rcases Nat.lt_or_ge (i + 1) j with hlt1 | hge1
                · exact no (i + 2) (by omega) (by omega) (b_of_handler h4)
                · obtain rfl : j = i + 1 := by omega
                  obtain ⟨q, -, l'', hpq, -, -, hsh, hop', -⟩ := h4
                  rcases hop with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨sb, cd, l', h, hst'⟩
                  · rw [hop'] at h; cases h
                  · rw [hop'] at h; cases h
                  · rw [hop'] at h; cases h
                  · obtain ⟨-, -, -, h1l, -, -, -, -, -, -, -, hj2', -, hnoStub⟩ :=
                      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hsh
                    have heq : cd = .Eq ∧ l' = h1l := by
                      have := Option.some.inj (h.symm.trans (by
                        have hcode : P.prog.opAt (st (i + 1)).func (q.val + 6) = some (.Jcc .Eq h1l) := by
                          have : P.prog.funcs[(st (i + 1)).func]? = some (P.W (st (i + 1)).func).mf.ops.val := by
                            cases hf' : P.prog.funcs[(st (i + 1)).func]? with
                            | some ops =>
                              exact congrArg some (hops _ _ hf')
                            | none => simp [opOf, MachEv.Prog.opAt, hf'] at hop'
                          simp [MachEv.Prog.opAt, this, hj2']
                        change P.prog.opAt (st (i + 1)).func (st (i + 1)).m.pc = _
                        rw [hpq]; exact hcode))
                      cases this; exact ⟨rfl, rfl⟩
                    rw [heq.2, hnoStub] at hst'
                    cases Result.ok_injective hst'
              · by_cases h4 : InHandler P st (i + 1)
                · obtain ⟨i0, h1', h2', hr, hz⟩ := h4
                  obtain ⟨-, hnl⟩ := hnd i0 (hin.le (by omega)) hr hz
                  rcases Nat.lt_or_ge j (i0 + 6) with hlt6 | hge6
                  · exact hnl j hin (by omega) (by omega) hop
                  · exact no (i0 + 6) (by omega) (by omega) (b_of_handlerChk hr hz)
                · exact no (i + 1) (by omega) hlt (b_of_produced hprod h1 h2 h3 h4)
    · obtain rfl : i = j := by omega
      exact leadCall_of F.code hop hfi hpi (I.ok _ _ h0)
  · rcases hu with hu | hh | ht
    · exact (no (i + 1) (by omega) hlt (b_of_unwind hu)).elim
    · exact (no (i + 1) (by omega) hlt (b_of_handler hh)).elim
    · exfalso
      obtain ⟨i0, rfl, hres, z⟩ := htr i (hin.le (by omega)) ht
      obtain ⟨-, hnl⟩ := hnd i0 (hin.le (by omega)) hres z
      rcases Nat.lt_or_ge j (i0 + 6) with hlt6 | hge6
      · exact hnl j hin (by omega) (by omega) hop
      · exact no (i0 + 6) (by omega) (by omega) (b_of_handlerChk hres z)

/-- **At a cut point, past the empty steps**, the walk's step is a path's first one, whose call is not the cut's
`Label`, or it is in a call with an empty step first, at no `End` of it. -/
theorem at_cut (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {R : WRun P mabi} (hB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) →
      ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {k g : Nat} (hk : Cut P R.T.st k) {pin : EntryPin} {ci : Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : OnWalk R g pin ci y (k, R.E k))
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c) :
    (y.2.2.1.step.val = 0 ∧ ∀ l, c.op = .Label l → c.pos.val ≠ (R.T.st k).m.pc) ∨
      ((∀ l, c.op ≠ .Label l) ∧ ¬ EdgeStep (P.W g) c y.2.2.1.step.val ∧
        ¬ HandlerClobStep (P.W g) c y.2.2.1.step.val) := by
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, ⟨trav, hp, -⟩, -, ht, -, hT, hr, -, hb⟩ := h
  have F := fn g hg
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  obtain ⟨hf, hs, _, _, -, I, -⟩ := hpcT
  obtain ⟨rfl, hi⟩ := at_start hB hC hE hk trav
  obtain ⟨b, c0, -, h0, -, nl⟩ := F.start ci hs
  have small := I.cap
  have hstep : ∃ ch, tr[i]? = some (y.2.2.1.step.val, ch) := by
    rcases step_of_trace hT ht hr with h | h
    · exact h
    · have := I.lt hc
      omega
  obtain ⟨ch, hstep⟩ := hstep
  unfold lead at hi
  split at hi
  · -- one empty step: still in the first step's call
    rename_i hl
    subst hi
    right
    obtain ⟨c1, h1, lc⟩ := lead_first fn hops abs hnd htr hg (hf.trans F.func) hs I hp hl
    have ha := List.getElem?_eq_getElem (I.lt h1)
    generalize (P.X g).segs.val[ci.val].steps.val[0]'(I.lt h1) = a at ha
    rcases trace_one hs ht ha hstep with hn | ⟨cd, t, e, hk, hn⟩
    · rw [hn] at hc ⊢
      obtain ⟨rfl, he⟩ := lc.next I h1 ha hc
      refine ⟨lc.not_label, fun ⟨hd, _, b, hb, hk⟩ => he hd b hb hk, ?_⟩
      rintro ⟨hd, ⟨cd, l, hop⟩, hjl, b, b', hb, hbk, hb', hb'k⟩
      obtain ⟨sb, hst⟩ : ∃ sb, mach_verify.segprod.stub_at c.pB (P.W g).mf l = ok (some sb) := by
        rcases lc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, sb, h, hst⟩ <;> rw [hop] at h <;> cases h
        exact ⟨sb, hst⟩
      obtain ⟨-, l2, ks, -, -, hl2, k1, hj2, -⟩ :=
        BeamcProofs.CertCheck.JccSteps.jcc_end c hop (by omega) hb' hb'k
      rcases hl2 with ⟨h0, -⟩ | ⟨sb', -, -, _, _, _, _, rfl⟩
      · rw [hst] at h0; cases Result.ok_injective h0
      · have hkb : (BeamcProofs.CertCheck.JccSteps.kinds c.pA)[c.pB.steps.val.length + 1]? = some b.kind := by
          unfold BeamcProofs.CertCheck.JccSteps.kinds
          rw [List.getElem?_map, ← hjl, hb, Option.map_some]
        rw [k1, List.getElem?_append_right (by rw [BeamcProofs.CertCheck.JccSteps.kinds_length]; omega),
          BeamcProofs.CertCheck.JccSteps.kinds_length] at hkb
        simp only [Nat.add_sub_cancel_left, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hkb
        rw [hbk] at hkb
        cases hkb
    · obtain ⟨rfl, he⟩ := lc.arm I h1 ha hk hn hc
      refine ⟨lc.not_label, fun ⟨hd, _⟩ => he hd, fun ⟨hd, _⟩ => he hd⟩
  · -- no empty step: the path's first step
    subst hi
    left
    obtain ⟨_, h2⟩ := trace_zero ht
    rw [hstep] at h2
    have hz : y.2.2.1.step.val = 0 := congrArg Prod.fst (Option.some.inj h2)
    rw [hz, h0] at hc
    cases hc
    exact ⟨hz, fun l hl => by rw [hp]; exact nl l hl⟩

/-- **`moved`**: past a boundary's empty steps the walk's step is not the cut `Label` the machine is at. -/
theorem moved_of (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {R : WRun P mabi} (hB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) →
      ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {k g : Nat} (stubB : AtCut P (R.T.st k) → ¬ InStub P R.T.st k) {pin : EntryPin} {ci : Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : OnWalk R g pin ci y (k, R.E k))
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    (hp : (R.T.st k).m.pc = c.pos.val) : ∀ l, c.op ≠ .Label l := by
  intro l hl
  have h' := h
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, -, -, -, -, -, -, -, hb⟩ := h'
  have F := fn g hg
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  have hat : AtCut P (R.T.st k) := by
    obtain ⟨e, he, hpe⟩ := F.cutLabel ci hpcT.2.1 _ c l hc hl
    unfold AtCut
    rw [hpcT.1, F.func]
    exact ⟨hg, e, he, hp.trans hpe⟩
  rcases at_cut fn hops hB hC hE abs hnd htr ⟨hat, stubB hat⟩ h hc with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1 l hl hp.symm
  · exact h1 l hl

/-- **At a `Jcc`'s cut edge the machine is at a cut point**, and the edge is not a path's first step. -/
theorem edgeAt_atCut {g : Nat} (F : FnFacts P g) (hg : g < P.nfun) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length)
    (I : Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 (P.X g).segs.val[ci.val].steps.val (P.W g).arF
      ((P.W g).C ci)) {σt : MachEv.State World} (hf : σt.func = g) {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64} (hc : (P.W g).C ci y.2.2.1.step.val = some c)
    (h : EdgeAt (P.W g) c σt d y) : AtCut P σt ∧ 0 < y.2.2.1.step.val := by
  obtain ⟨hstepE, -, cond, l, l', hop, hel, hp⟩ := h
  rcases hstepE with ⟨hd, -, b, hb', hk⟩ | ⟨hd, -, hj1, b, b', hb, hbk, hb', hk⟩
  · -- the step is one the call pushed
    have ha := List.getElem?_eq_getElem (I.lt hc)
    obtain ⟨c1, h1, o, -⟩ := I.get _ _ ha
    rw [hc] at h1
    cases h1
    have lo : c.pB.steps.val.length ≤ y.2.2.1.step.val := by
      cases o with
      | stepped hr _ _ _ => rw [hd] at hr; cases hr
      | inCall lo _ _ _ => exact lo
    obtain ⟨-, l2, ks, e, v, hl2, -, hj, -, hcc, ⟨hne, -⟩, -⟩ :=
      BeamcProofs.CertCheck.JccSteps.jcc_end c hop lo hb' hk
    have hll : l2 = l' ∧ 0 < ks.length := by
      rcases hl2 with ⟨h1, h2, _, _, _, h3 | h3⟩ | ⟨sb, h1, h2, _, _, _, _, h3⟩ <;>
        rcases hel with ⟨h4, h5⟩ | ⟨sb', h4, h5⟩ <;> rw [h1] at h4 <;> cases Result.ok_injective h4 <;>
          exact ⟨h2.trans h5.symm, by rw [h3]; simp⟩
    obtain ⟨rfl, hks⟩ := hll
    refine ⟨?_, by omega⟩
    obtain ⟨e', he, hpe⟩ := F.edgeCut ci hs _ c l2 e hc hcc hne
    unfold AtCut
    rw [hf]
    exact ⟨hg, e', he, hp.trans hpe⟩
  · -- `handler_jcc` clobber right before the `End Edge`
    obtain ⟨-, l2, ks, e, v, hl2, -, -, -, hcc, ⟨hne, -⟩, -⟩ :=
      BeamcProofs.CertCheck.JccSteps.jcc_end c hop (by omega) hb' hk
    have hll : l2 = l' := by
      rcases hl2 with ⟨h1, h2, -⟩ | ⟨sb, h1, h2, -⟩ <;>
        rcases hel with ⟨h4, h5⟩ | ⟨sb', h4, h5⟩ <;> rw [h1] at h4 <;> cases Result.ok_injective h4 <;>
          exact h2.trans h5.symm
    subst hll
    refine ⟨?_, by omega⟩
    obtain ⟨e', he, hpe⟩ := F.edgeCut ci hs _ c l2 e hc hcc hne
    unfold AtCut
    rw [hf]
    exact ⟨hg, e', he, hp.trans hpe⟩

/-- **`notEdge`**: past a boundary's empty steps the walk has no `Jcc`'s cut edge left to take. -/
theorem notEdge_of (fn : ∀ g, g < P.nfun → FnFacts P g)
    (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {R : WRun P mabi} (hB : R.B = B P R.T.st)
    (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
    (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) →
      ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
      (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
      ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
    (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
    {k g : Nat} (stubB : AtCut P (R.T.st k) → ¬ InStub P R.T.st k) {pin : EntryPin} {ci : Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : OnWalk R g pin ci y (k, R.E k))
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    (hc : (P.W g).C ci y.2.2.1.step.val = some c) : ¬ EdgeAt (P.W g) c (R.T.st k) d y := by
  intro ed
  have h' := h
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, -, -, -, -, -, -, -, hb⟩ := h'
  have F := fn g hg
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  obtain ⟨hf, hs, _, _, -, I, -⟩ := hpcT
  obtain ⟨hat, hpos⟩ := edgeAt_atCut F hg hs I (hf.trans F.func) hc ed
  rcases at_cut fn hops hB hC hE abs hnd htr ⟨hat, stubB hat⟩ h hc with ⟨hz, -⟩ | ⟨-, h1, h2⟩
  · omega
  · exact ed.1.elim h1 h2

variable {s0 : MachEv.State World} {σ0 : State World}

/-- **For any trajectory of a producer**, a raised `try/catch` `ApplyMfa` handler check yields `HandlerJump`
at `i + 8` and no `LeadOp` at `i + 1..i + 8` (`CmpRI`, `Jcc Eq, l_rerr`, `Label`, `MovRI`, `Jmp`, `Label`, `CmpRI`,
`Jcc Eq, h1`). -/
theorem hnd_of (hP : MacroWindow.ProducerOf P) {τ : Traj (edgeW P mabi) s0} :
    ∀ i, InLen τ.len (i + 1) → AtHandlerResolver P (τ.st i) → (τ.st (i + 1)).m.regs P.arch.retReg = 0 →
      (InLen τ.len (i + 8) → HandlerJump P (τ.st (i + 8))) ∧
      ∀ m, InLen τ.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (τ.st m) := by
  intro i hi1 hr z
  have hj : InLen τ.len (i + 8) → HandlerJump P (τ.st (i + 8)) := fun hi8 =>
    ((MacroWindow.handler_state hP hi8 (by omega) (by omega) hr z).2.2 rfl).1
  refine ⟨hj, fun m hm h1 h2 hl => ?_⟩
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hr
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i hi1)
  obtain ⟨hres', -, -⟩ := hrow
  rw [hP.next c hcr] at hres'
  obtain ⟨hpc1, hfn1, -⟩ := hres'
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨hlp, hbelow, huniq, _⟩ := hP.tramp _ _ hops
  subst hmf
  obtain ⟨hcmp0, l_rerr, l_chk, h1l, lp_rerr, d_nv, imm_nv, imm_chk,
    hj1, hlp_rerr, hlbl_rerr, _, hmov, _, hjmp, hlbl_chk, hcmp1, _, hj2⟩ :=
    MacroWindow.resolver_tramp_spec hshape hlp hbelow
  have at_ : ∀ r, P.prog.opAt (τ.st i).func r = (P.W (τ.st i).func).mf.ops.val[r]? := by
    intro r; simp [MachEv.Prog.opAt, hops]
  have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn1, hpc1, at_, hq]; exact hcmp0
  rcases Nat.lt_or_ge m (i + 2) with hlt | hge
  · obtain rfl : m = i + 1 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (unfold opOf at h; rw [ho1] at h; cases h)
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hm.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
  have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hq]; exact hj1
  rcases Nat.lt_or_ge m (i + 3) with hlt | hge
  · obtain rfl : m = i + 2 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨sb, _, l, h, hst⟩ <;> (unfold opOf at h; rw [ho2] at h; cases h)
    have hlt2 := (List.getElem?_eq_some_iff.mp hj1).1
    let p' := { (P.W (τ.st i).func).p0 with resolver_pos := q }
    have hres' : mach_verify.segprod.resolver_handler_call_at p' (P.W (τ.st i).func).mf p'.resolver_pos = ok true :=
      BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr (p := p') (p' := (P.W (τ.st i).func).p0)
        ⟨rfl, rfl, rfl, rfl⟩ hshape
    have hst' := hst
    rw [f2, ← BeamcProofs.CertCheck.SegprodTrace.stub_at_congr (p := (P.W (τ.st i).func).p0) (p' := p')
      ⟨rfl, rfl, rfl, rfl⟩] at hst'
    exact noStub_of_resolver_handler_call hres'
      (pos := UScalar.ofNatCore (q.val + 2) (by have := (P.W (τ.st i).func).mf.ops.property; scalar_tac))
      (by simp) (by simp [p']) hj1 hst'
  have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp
  obtain ⟨q3, hq3_lbl, e3⟩ := MacroWindow.local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2
    (τ.step (i + 2) (hm.le (by omega)))
  have hq3_eq : q3 = lp_rerr.val := by
    obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
    rcases heq with heq | _
    · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
    · have := hbelow q3 l_rerr hq3_lbl
      have := hlp.1
      omega
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
  have ho3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
  rcases Nat.lt_or_ge m (i + 4) with hlt | hge
  · obtain rfl : m = i + 3 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (unfold opOf at h; rw [ho3] at h; cases h)
  have e4 := MacroWindow.local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i + 3) (hm.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have ho4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = some (.MovRI d_nv imm_nv) := by
    rw [f4, p4, at_]; exact hmov
  rcases Nat.lt_or_ge m (i + 5) with hlt | hge
  · obtain rfl : m = i + 4 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (unfold opOf at h; rw [ho4] at h; cases h)
  have e5 := MacroWindow.local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i + 4) (hm.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
  have ho5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_]; exact hjmp
  rcases Nat.lt_or_ge m (i + 6) with hlt | hge
  · obtain rfl : m = i + 5 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (unfold opOf at h; rw [ho5] at h; cases h)
  obtain ⟨q6, hq6_lbl, e6⟩ := MacroWindow.local_step_jmp (by rw [f5]; exact hops) ho5
    (τ.step (i + 5) (hm.le (by omega)))
  have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
  have f6 : (τ.st (i + 6)).func = (τ.st i).func := by rw [e6]; exact f5
  have p6 : (τ.st (i + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
  have ho6 : P.prog.opAt (τ.st (i + 6)).func (τ.st (i + 6)).m.pc = some (.Label l_chk) := by
    rw [f6, p6, at_]; exact hlbl_chk
  rcases Nat.lt_or_ge m (i + 7) with hlt | hge
  · obtain rfl : m = i + 6 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (unfold opOf at h; rw [ho6] at h; cases h)
  have e7 := MacroWindow.local_step_label (by rw [f6]; exact hops) ho6 (τ.step (i + 6) (hm.le (by omega)))
  have f7 : (τ.st (i + 7)).func = (τ.st i).func := by rw [e7]; exact f6
  have p7 : (τ.st (i + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
  have ho7 : P.prog.opAt (τ.st (i + 7)).func (τ.st (i + 7)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) := by
    rw [f7, p7, at_]; exact hcmp1
  rcases Nat.lt_or_ge m (i + 8) with hlt | hge
  · obtain rfl : m = i + 7 := by omega
    rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (unfold opOf at h; rw [ho7] at h; cases h)
  obtain rfl : m = i + 8 := by omega
  obtain ⟨_, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i + 7) (hm.le (by omega)))
  have f8 : (τ.st (i + 8)).func = (τ.st i).func := by rw [e8]; exact f7
  have p8 : (τ.st (i + 8)).m.pc = q.val + 6 := by rw [e8]; simp [MState.adv, MState.setFlags, p7]
  have ho8 : P.prog.opAt (τ.st (i + 8)).func (τ.st (i + 8)).m.pc = some (.Jcc .Eq h1l) := by
    rw [f8, p8, at_]; exact hj2
  rcases hl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨sb, _, l, h, hst⟩ <;> (unfold opOf at h; rw [ho8] at h; cases h)
  obtain ⟨-, -, _, _, _, _, -, -, -, -, -, hj2', -, hnoStub⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hshape
  have heq_h1 := Option.some.inj (hj2.symm.trans hj2')
  cases heq_h1
  rw [f8] at hst
  rw [hnoStub] at hst
  cases Result.ok_injective hst

/-- **`BoundaryOwes` of a followed run** whose empty steps are EMPTY-STEPS' (`EmptySteps.E`): left is T6's
`stubB`, outside the propagation codes. -/
theorem boundaryOwes_empty (hP : MacroWindow.ProducerOf P) {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ)
    (hB : F.B = B P τ.st) (hC : F.Cut = CutAt P τ.st) (hE : F.E = E P τ.st τ.len) (hU : F.U = Raising P τ.st)
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) {n : Nat} (hin : InLen τ.len n)
    (R : AbsorbedOf.ResolverOk P τ.st n)
    (fn : ∀ g, g < P.nfun → FnFacts P g) (T : ∀ g, g < P.nfun → AbsorbedOf.TableOf P g)
    (stubB : ∀ k, k ≤ n → B P τ.st k → ¬ InProp P τ.st k → AtCut P (τ.st k) → ¬ InStub P τ.st k) :
    BoundaryOwes F n := by
  have np : ∀ {k g pin ci y}, OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
      ¬ InProp P τ.st k := by
    rintro k g pin ci y ⟨-, _, _, _, _, _, _, _, _, _, _, trav, -⟩ h
    have h' : ¬ F.U k := trav.2.2
    rw [hU] at h'
    exact h' (.inl h)
  have abs : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) →
      ¬ B P τ.st (i + 1) → AbsorbedAt P τ.st g i := fun g hg i hi nb =>
    AbsorbedOf.absorbed_inside hP h0 hz R (T g hg) hi nb
  have fn' : ∀ g, g < P.nfun → FnFacts (CutWholeBootRun.withProph P F.cm F.ma F.pw) g :=
    fun g hg => (fn g hg).withProph _ _ _
  have hnd := hnd_of (P := CutWholeBootRun.withProph P F.cm F.ma F.pw) ⟨hP.ops, hP.cret, hP.next, hP.tramp⟩ (τ := τ)
  have htr : ∀ i, InLen τ.len (i + 1) →
      WalkReach.TrampolineJump (CutWholeBootRun.withProph P F.cm F.ma F.pw) (τ.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver (CutWholeBootRun.withProph P F.cm F.ma F.pw) (τ.st i0) ∧
        (τ.st (i0 + 1)).m.regs (CutWholeBootRun.withProph P F.cm F.ma F.pw).arch.retReg = 0 := by
    intro i hi ht
    obtain ⟨q, c, l, hp, hcal, hcr, hshape, -, hcond⟩ := ht
    have hcal_p : P.tbl.calleeAt P.prog (τ.st i).func q.val = some c := hcal
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
      cases hf' : P.prog.funcs[(τ.st i).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal_p
    have hmf := hP.ops _ _ hops
    subst hmf
    obtain ⟨o1, l', -, -, -, o2, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hshape
    have at_ : ∀ r, P.prog.opAt (τ.st i).func r = (P.W (τ.st i).func).mf.ops.val[r]? := by
      intro r; simp [MachEv.Prog.opAt, hops]
    have ho1 : P.prog.opAt (τ.st i).func (q.val + 1) =
        some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
      rw [at_]; exact o1
    have ho2 : P.prog.opAt (τ.st i).func (q.val + 2) = some (.Jcc .Eq l') := by
      rw [at_]; exact o2
    have hruni : (τ.st i).outcome = .running := MacroPred.edge_running (τ.step i hi)
    obtain ⟨i1, rfl, f1, p1⟩ := MacroPred.pred_at (p := q.val + 1) h0 hz (hi.le (by omega)) hruni rfl hp
      (by simp [MachEv.AbiTable.calleeAt, ho2]) (fun _ h => by rw [ho2] at h; cases h) (by
      rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [ho1] at h; cases h))
    have in1 : InLen τ.len i1 := hi.le (by omega)
    obtain ⟨i0, rfl, f0, p0⟩ := MacroPred.pred_at (p := q.val) h0 hz in1
      (MacroPred.edge_running (τ.step i1 (hi.le (by omega)))) f1 p1
      (by simp [MachEv.AbiTable.calleeAt, ho1]) (fun _ h => by rw [ho1] at h; cases h) (by
      rintro ⟨h, -⟩; rw [hcal_p] at h; cases h)
    have hr0 : AtHandlerResolver (CutWholeBootRun.withProph P F.cm F.ma F.pw) (τ.st i0) :=
      ⟨⟨c, by rw [f0, p0]; exact hcal, hcr⟩, q, p0, by rw [f0]; exact hshape⟩
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI (by rw [f1, p1]; exact ho1) (τ.step (i0 + 1) (hi.le (by omega)))
    have z0 : (τ.st (i0 + 1)).m.regs P.arch.retReg = 0 := by
      rw [e2] at hcond
      simp only [MState.condition, MState.setFlags, MState.adv, cmpCond] at hcond
      rw [hP.cret] at hcond
      simpa using hcond
    exact ⟨i0, rfl, hr0, z0⟩
  refine AbsorbedOf.boundaryOwes_of hP F h0 hz hin R (fun g hg => (fn g hg).func) T ?_ ?_
  · intro k hk hb g pin ci y h c hc hp
    exact moved_of (P := CutWholeBootRun.withProph P F.cm F.ma F.pw) (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) fn' (fun g ops h => hP.ops g ops h) hB hC hE abs hnd htr (stubB k hk hb (np h)) h hc hp
  · intro k hk hb g pin ci y h c d hc
    exact notEdge_of (P := CutWholeBootRun.withProph P F.cm F.ma F.pw) (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) fn' (fun g ops h => hP.ops g ops h) hB hC hE abs hnd htr (stubB k hk hb (np h)) h hc

/-- **For any trajectory of a producer from an empty stack at pc 0**, a taken cold trampoline jump `q + 2`
came from `AtHandlerResolver` at `i - 2` with `retReg = 0` at `i - 1`. -/
theorem htr_of (hP : MacroWindow.ProducerOf P) {τ : Traj (edgeW P mabi) s0}
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) :
    ∀ i, InLen τ.len (i + 1) → WalkReach.TrampolineJump P (τ.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (τ.st i0) ∧ (τ.st (i0 + 1)).m.regs P.arch.retReg = 0 := by
  intro i hi ht
  obtain ⟨q, c, l, hp, hcal, hcr, hshape, -, hcond⟩ := ht
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  subst hmf
  obtain ⟨o1, l', -, -, -, o2, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hshape
  have at_ : ∀ r, P.prog.opAt (τ.st i).func r = (P.W (τ.st i).func).mf.ops.val[r]? := by
    intro r; simp [MachEv.Prog.opAt, hops]
  have ho1 : P.prog.opAt (τ.st i).func (q.val + 1) =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [at_]; exact o1
  have ho2 : P.prog.opAt (τ.st i).func (q.val + 2) = some (.Jcc .Eq l') := by
    rw [at_]; exact o2
  have hruni : (τ.st i).outcome = .running := MacroPred.edge_running (τ.step i hi)
  obtain ⟨i1, rfl, f1, p1⟩ := MacroPred.pred_at (p := q.val + 1) h0 hz (hi.le (by omega)) hruni rfl hp
    (by simp [MachEv.AbiTable.calleeAt, ho2]) (fun _ h => by rw [ho2] at h; cases h) (by
    rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [ho1] at h; cases h))
  have in1 : InLen τ.len i1 := hi.le (by omega)
  obtain ⟨i0, rfl, f0, p0⟩ := MacroPred.pred_at (p := q.val) h0 hz in1
    (MacroPred.edge_running (τ.step i1 (hi.le (by omega)))) f1 p1
    (by simp [MachEv.AbiTable.calleeAt, ho1]) (fun _ h => by rw [ho1] at h; cases h) (by
    rintro ⟨h, -⟩; rw [hcal] at h; cases h)
  have hr0 : AtHandlerResolver P (τ.st i0) :=
    ⟨⟨c, by rw [f0, p0]; exact hcal, hcr⟩, q, p0, by rw [f0]; exact hshape⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI (by rw [f1, p1]; exact ho1) (τ.step (i0 + 1) (hi.le (by omega)))
  have z0 : (τ.st (i0 + 1)).m.regs P.arch.retReg = 0 := by
    rw [e2] at hcond
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond] at hcond
    rw [hP.cret] at hcond
    simpa using hcond
  exact ⟨i0, rfl, hr0, z0⟩

end BeamcProofs.RouteB.Checker.EmptyMoved
