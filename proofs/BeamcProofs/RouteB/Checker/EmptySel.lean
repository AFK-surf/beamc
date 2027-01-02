import BeamcProofs.CertCheck.CutHopTgt
import BeamcProofs.CertCheck.TailLandOf
import BeamcProofs.RouteB.Checker.EmptyInner

/-!
# The walk's step at an empty step (EMPTY-STEPS; LV)

At a position `(k, e)` with `e < EmptySteps.E k` the walk is at one of two steps (`empty_call`):

* the first step of a call that pushes an empty step first (`LeadCall`), with `(k, e + 1)` no cut point: the walk's
  next step is of the same call and past its first (`empty_next`), so `StepHop`'s `EmptyPos` (`emptyPos_empty`) and
  P4's selection `TgtSel` (`tgtSel_empty`) hold there;
* the `End` of a path that arrives at the cut point `(k, e + 1)`, which has no next step.

Which one it is, `EmptyPos` says: `TgtPc` reads the machine's state only, and the state is the same before and after an
empty step. Named premise: `stubB` (T6: no boundary at a cut is inside a cold stub).
-/

namespace BeamcProofs.RouteB.Checker.EmptySel

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt MTrace)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.BranchHopOf (CutLabels branch_call)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyArm
open BeamcProofs.RouteB.Checker.EmptyInner
open BeamcProofs.RouteB.Checker.EmptyMoved
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-! ## The producer's side -/

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {c : Call W.mf W.sigs W.atoms}

theorem lead_notTail (h : LeadCall c) : ¬ TailRes W c := by
  rintro ⟨-, ho, -⟩
  rcases ho with ⟨_, _, -, hop⟩ | ⟨_, hop⟩ | ⟨_, hop⟩ <;>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> (rw [hop] at h; cases h)

/-- Its first step is no `End Edge`. -/
theorem lead_notEdge (h : LeadCall c) : ¬ EdgeStep W c c.pB.steps.val.length := by
  rintro ⟨hr, -, b, hb, hk⟩
  obtain ⟨st, hs, hks, -⟩ := h.float hr
  rw [hs] at hb
  cases hb
  rw [hks] at hk
  cases hk

variable (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
include I

/-- **From the first step of a call with an empty step first the walk goes on in the call**, to no `End` it pushed
(`LeadCall.next` at any step). -/
theorem lead_stays (h : LeadCall c) {n : Nat} {a : SymStep} (ha : steps[n]? = some a) (hc : W.C ci n = some c)
    (hn : n = c.pB.steps.val.length) :
    (∀ cd t e, a.kind ≠ .Branch cd t e) ∧ ∀ c', W.C ci a.next.val = some c' →
      c' = c ∧ ¬ EdgeStep W c a.next.val := by
  obtain ⟨c1, h1, o, lk, -⟩ := I.get n a ha
  rw [hc] at h1
  cases h1
  refine ⟨fun cd t e hk => ?_, fun c' hc' => ?_⟩
  · obtain ⟨cond, l, b, t', e', hop, lo, hb, hkb⟩ := branch_call o hk
    exact h.no_branch hop lo hb _ _ _ hkb
  · have hne : a.next ≠ opt_verify.seg.NONE := by
      intro he
      rw [he] at hc'
      have := I.lt hc'
      have := I.cap
      omega
    cases hr : c.r with
    | Err e =>
      obtain ⟨c2, hc2, f⟩ := lk hne
      rw [hc'] at hc2
      cases hc2
      refine ⟨?_, fun h => by have h1 := h.1; rw [hr] at h1; cases h1⟩
      rcases f with f | ⟨_, hx, -⟩
      · exact f.symm
      · unfold Call.exit at hx
        rw [hr] at hx
        cases hx
    | Ok o' =>
      obtain ⟨st, hs, hk, hin, hd⟩ := h.float hr
      have hlt := (List.getElem?_eq_some_iff.mp hs).1
      subst hn
      cases o with
      | stepped _ hj _ _ => omega
      | @inCall lo b hb same _ =>
        rw [hs] at hb
        cases hb
        have hka : a.kind = .Float := by
          have h1 := same.1
          rw [hk] at h1
          exact kind_of_skel h1 fun _ _ _ e => by cases e
        obtain ⟨h1, h2⟩ := I.stay _ a c ha hc hin (.inl hka) hne
        rw [hc'] at h1
        refine ⟨Option.some.inj h1, ?_⟩
        rintro ⟨hdone, -, b, hb, hkb⟩
        rw [hr] at hdone
        cases hdone
        obtain ⟨sg, hsg, hn⟩ := hd rfl
        rw [h2 (fun _ _ h => by rw [hr] at h; cases h) st hs, hsg] at hb
        cases hb
        exact hn hkb

/-- A `Jcc`'s cut edge is an `End`. -/
theorem edge_end {n : Nat} {a : SymStep} (ha : steps[n]? = some a) (h : EdgeStep W c n) (hc : W.C ci n = some c) :
    a.kind = .End := by
  obtain ⟨hr, -, b, hb, hk⟩ := h
  obtain ⟨-, b', hb', same⟩ := pushed_step I (fun _ _ h => by rw [hr] at h; cases h) ha hc
  rw [hb] at hb'
  cases hb'
  have h1 := same.1
  rw [hk] at h1
  exact kind_of_skel h1 fun _ _ _ e => by cases e

/-- The step of a `Label`'s call is an `End`: the producer walks over any other `Label`. -/
theorem label_end {n : Nat} {a : SymStep} (ha : steps[n]? = some a) {l : U32} (hop : c.op = .Label l)
    (hc : W.C ci n = some c) : a.kind = .End := by
  have e := c.eq
  rw [hop] at e
  have nst : ∀ k ws, c.r ≠ .Ok (.Step k ws) := by
    intro k ws hr
    rw [hr] at e
    obtain ⟨-, -, ⟨h, -⟩ | ⟨_, h, -⟩⟩ := BeamcProofs.RouteB.E2.one_op_label e <;> cases h
  obtain ⟨lo, b, hb, same⟩ := pushed_step I nst ha hc
  have h1 := same.1
  rw [isEnd_skel ((one_op_ie_Label e).new n b lo hb).2] at h1
  exact kind_of_skel h1 fun _ _ _ e => by cases e

end Producer

/-- Every step a path visits is one of the segment's. -/
theorem armRun_step {s : opt_verify.seg.Segment} {st : Nat} {arms : List U32} {tr : List (Nat × Nat)}
    (r : ArmRun s st arms tr) : ∀ {i n ch : Nat}, tr[i]? = some (n, ch) → ∃ a, s.steps.val[n]? = some a := by
  have key : ∀ {st n ch c : Nat} {stp : SymStep}, s.steps.val[st]? = some stp → (st, c) = (n, ch) →
      ∃ a, s.steps.val[n]? = some a := by
    intro st n ch c stp hs h
    cases h
    exact ⟨_, hs⟩
  induction r with
  | stop hs _ | fail hs _ _ =>
    intro i n ch h
    cases i with
    | zero => exact key hs (by simpa using h)
    | succ i => simp at h
  | pass hs _ _ _ ih | float hs _ _ _ ih | branch hs _ _ _ ih | plain hs _ _ ih =>
    intro i n ch h
    cases i with
    | zero => exact key hs (by simpa using h)
    | succ i => exact ih (by simpa using h)

variable {World : Type}

/-! ## The walk of a run -/

/-- **An accepted run at `i` has a walk state there**, at its trace's step, with the machine where `TgtPc` says. -/
theorem at_inv {X : CutCtx World} {W : SegCalls} {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c : Nat} {π : Nat → Nat} {i : Nat}
    {σs : FullMachine.State World} {σt : MachEv.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv X eC pin cm ma pw W c π i σs σt) {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hp : InvPath X c π i pi ci ar0 w0 tr) :
    ∃ y ch, TgtPc X W pin ci σt y ∧ tr[i]? = some (y.2.2.1.step.val, ch) := by
  obtain ⟨hcc, hA, ht, hlt, hch⟩ := hp
  obtain ⟨y, psT, lits, hT, hr, fa, vu⟩ := tgtAt_facts hA ht i hlt
  have hpcT : TgtPc X W pin ci σt y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := (hI pi ci ar0 w0 tr hcc hA ht hlt hch y psT lits hT fa vu hr).1
    exact h
  have h' := hpcT
  obtain ⟨-, _, c1, _, -, I, hc, -⟩ := h'
  rcases step_of_trace hT ht hr with ⟨ch, h⟩ | h
  · exact ⟨y, ch, hpcT, h⟩
  · have := I.lt hc
    have := I.cap
    omega

variable {P : WProg World} {mabi : MachEv.Abi}

/-- **In a tail resolver's exit no empty step is ahead**: the machine is at the `FrameExit` or the `TailJmpInd`, and
the activation ends there, at a boundary. -/
theorem tail_noLeads {st : Nat → MachEv.State World} {len : Option Nat} {g k : Nat}
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val)
    (step : ∀ j, InLen len (j + 1) →
      ∃ evs, MachEvStep P.arch mabi P.prog P.tbl P.runtime (st j) evs (st (j + 1)))
    (hf : (st k).func = g) {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {d : I64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (tl : TailAt (P.W g) c (st k) d y) : ¬ Leads P st len k := by
  rintro ⟨-, j, hkj, hin, no, -, -, hop⟩
  obtain ⟨⟨-, -, _, n, -, -, h3, h4⟩, h⟩ := tl
  have opk : ∀ {s : MachEv.State World} {p : Nat} {op}, s.func = g → s.m.pc = p →
      (P.W g).mf.ops.val[p]? = some op → opOf P s = some op := by
    intro s p op h1 h2 h3
    unfold opOf MachEv.Prog.opAt
    rw [h1, code, h2]
    exact h3
  have nlead : ∀ {s : MachEv.State World} {op}, opOf P s = some op → LeadOp P s →
      (∃ n, op = .FrameExit n) ∨ (∃ r, op = .TailJmpInd r) → False := by
    intro s op h1 h2 h3
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, -⟩ <;> rw [h1] at h <;>
      rcases h3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h
  rcases h with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · have ok0 := opk hf hp h3
    have hne : j ≠ k := by
      rintro rfl
      exact nlead ok0 hop (.inl ⟨_, rfl⟩)
    obtain ⟨evs, hs⟩ := step k (hin.le (by omega))
    obtain ⟨hf1, hp1, -⟩ := BeamcProofs.CertCheck.SegprodLand.mev_frameExit_pins hs ok0
    have ok1 := opk (hf1.trans hf) (show (st (k + 1)).m.pc = c.pos.val + 4 by omega) h4
    have hne1 : j ≠ k + 1 := by
      rintro rfl
      exact nlead ok1 hop (.inr ⟨_, rfl⟩)
    exact no (k + 2) (by omega) (by omega) (b_of_end ⟨_, ok1, trivial⟩)
  · have ok0 := opk hf hp h4
    have hne : j ≠ k := by
      rintro rfl
      exact nlead ok0 hop (.inr ⟨_, rfl⟩)
    exact no (k + 1) (by omega) (by omega) (b_of_end ⟨_, ok0, trivial⟩)

section Run
variable (fn : ∀ g, g < P.nfun → FnFacts P g)
  (hops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val) {R : WRun P mabi} (hB : R.B = B P R.T.st)
  (hC : R.Cut = CutAt P R.T.st) (hE : R.E = E P R.T.st R.T.len)
  (abs : ∀ g, g < P.nfun → ∀ i, InLen R.T.len (i + 1) → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
  (hnd : ∀ i, InLen R.T.len (i + 1) → AtHandlerResolver P (R.T.st i) →
    (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
    (InLen R.T.len (i + 8) → HandlerJump P (R.T.st (i + 8))) ∧
    ∀ m, InLen R.T.len m → i < m → m ≤ i + 8 → ¬ LeadOp P (R.T.st m))
  (htr : ∀ i, InLen R.T.len (i + 1) → WalkReach.TrampolineJump P (R.T.st i) →
    ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0)
  {g k e k0 i : Nat} (hg : g < P.nfun) (CL : CutLabels P g)
  (stubB : AtCut P (R.T.st k) → ¬ InStub P R.T.st k)
  (sf : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length), SegFwd (P.X g).segs.val[ci.val])
  {c : Nat} (trav : R.Trav g c k0 i (k, e)) (he : e < R.E k)
include fn hops hB hC hE abs hnd htr hg CL stubB sf trav he

/-- **The walk's step at an empty step**: a call's empty first step, or the `End` of the path that arrives at the
cut point after it, a cut `Label`'s or a `Jcc`'s. `pos`: `EmptyPos` of the path. -/
theorem empty_call {pi ci : Usize} (hci : ci.val = c) {tr : List (Nat × Nat)} (ht : PathTrace (P.X g) pi ci tr)
    {pin : EntryPin} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ch : Nat}
    (hstep : tr[i]? = some (y.2.2.1.step.val, ch)) (hpc : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y)
    (pos : ∀ cl, (P.W g).C ci y.2.2.1.step.val = some cl → e = 0 → i = 0 ∨
      y.2.2.1.step.val = cl.pB.steps.val.length ∨
      (EdgeStep (P.W g) cl y.2.2.1.step.val ∧ R.Cut (k, e + 1)) ∨
      (HandlerClobStep (P.W g) cl y.2.2.1.step.val ∧ R.Cut (k, e + 2)) ∨
      TailRes (P.W g) cl)
    (pos2 : ∀ cl, (P.W g).C ci y.2.2.1.step.val = some cl → e ≠ 0 → ¬ R.Cut (k, e) →
      y.2.2.1.step.val ≠ cl.pB.steps.val.length ∧
      (EdgeStep (P.W g) cl y.2.2.1.step.val → R.Cut (k, e + 1)) ∧
      ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val) :
    ∃ cl, (P.W g).C ci y.2.2.1.step.val = some cl ∧
      ((LeadCall cl ∧ y.2.2.1.step.val = cl.pB.steps.val.length ∧ ¬ R.Cut (k, e + 1)) ∨
        ((∀ (hs : ci.val < (P.X g).segs.val.length) a,
          (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a → a.kind = .End) ∧
          R.Cut (k, e + 1) ∧
          ((∃ l, cl.op = .Label l ∧ cl.pos.val = (R.T.st k).m.pc) ∨
            ∃ d, EdgeAt (P.W g) cl (R.T.st k) d y)) ∨
        ((HandlerClobArr P R.T.st k ∧ e < arr P R.T.st k ∧ ((∃ l, cl.op = .Label l) ∨
            (cl.pB.steps.val.length < y.2.2.1.step.val ∧
              ¬ EdgeStep (P.W g) cl y.2.2.1.step.val ∧
              ¬ HandlerClobStep (P.W g) cl y.2.2.1.step.val ∧
              ¬ TailRes (P.W g) cl))) ∨
          (HandlerClobStep (P.W g) cl y.2.2.1.step.val ∧ R.Cut (k, e + 2)))) := by
  subst hci
  obtain ⟨trav, hp, -⟩ := trav
  have F := fn g hg
  obtain ⟨hf, hs, c, d, -, I, hc, arm, -⟩ := hpc
  have hfg := hf.trans F.func
  have hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1 := by
    intro x hx
    rw [hC] at hx
    rw [hB, hE]
    exact cutB x hx
  have hC' : ∀ x, R.Cut x → x.2 = arr P R.T.st x.1 := fun x hx => by rw [hC] at hx; exact hx.2
  have leads : ∀ {n}, n < lead P R.T.st R.T.len k → Leads P R.T.st R.T.len k ∧ n = 0 := by
    intro n hn
    unfold lead at hn
    split at hn
    · exact ⟨by assumption, by omega⟩
    · omega
  have he' : e < arr P R.T.st k + lead P R.T.st R.T.len k := by
    rw [hE] at he
    exact he
  refine ⟨c, hc, ?_⟩
  obtain ⟨-, _, -, ⟨h1, -⟩ | ⟨hlt, -, hno⟩⟩ := trav.shape hCB
  · -- the path starts here: it is before its first call's empty step
    obtain rfl : k = k0 := h1
    have hi : arr P R.T.st k + i = e := trav_start hCB hC' trav rfl
    obtain ⟨hl, rfl⟩ := leads (n := i) (by omega)
    obtain ⟨c0, h0, lc⟩ := lead_first fn hops abs hnd htr hg hfg hs I hp hl
    obtain ⟨_, h2⟩ := trace_zero ht
    rw [hstep] at h2
    have hz : y.2.2.1.step.val = 0 := congrArg Prod.fst (Option.some.inj h2)
    have hz0 := I.at_zero h0
    have hcc := hc
    rw [hz, h0] at hcc
    cases hcc
    refine .inl ⟨lc, by omega, fun h => ?_⟩
    have h3 : e + 1 = arr P R.T.st k := hC' _ h
    omega
  · have hi : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · have : k = k0 := trav_zero trav h
        have hlt' : k0 < k := hlt
        omega
      · exact h
    have hpos := trace_pos ht (sf ci) hi hstep
    by_cases hcut : Cut P R.T.st k
    · -- the path arrives at a cut point: only its `End` (or `handler_jcc` `Float` clobber) is left
      right
      by_cases hcl0 : HandlerClobStep (P.W g) c y.2.2.1.step.val
      · have hcut2 : R.Cut (k, e + 2) := by
          by_cases he0 : e = 0
          · rcases pos c hc he0 with h | h | ⟨hE, -⟩ | ⟨-, h2⟩ | h
            · omega
            · obtain ⟨-, -, hj, -⟩ := hcl0; omega
            · obtain ⟨-, -, b, hb, hkb⟩ := hE
              obtain ⟨-, -, -, b', _, hb', hkb', -⟩ := hcl0
              rw [hb] at hb'; cases hb'; rw [hkb] at hkb'; cases hkb'
            · exact h2
            · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hcl0
              exact (h.2.1.ne_jcc cond l hop).elim
          · exact absurd hcl0 (pos2 c hc he0 (hno e (Nat.le_refl e))).2.2
        exact .inr (.inr ⟨hcl0, hcut2⟩)
      have hat := hcut.1
      unfold AtCut at hat
      rw [hfg] at hat
      obtain ⟨-, x, hx, hpx⟩ := hat
      obtain ⟨g1, g2⟩ := CL x hx
      rw [← hpx] at g1 g2
      rcases arm with ⟨-, tl, ⟨land, stop⟩ | ⟨h0, ne⟩⟩ | tl | ed
      · obtain ⟨l', hl'⟩ : ∃ l', (P.W g).mf.ops.val[(R.T.st k).m.pc]? = some (.Label l') := by
          by_cases hz : (R.T.st k).m.pc = 0
          · exact land hz
          · exact g1 hz
        have hpc : c.pos.val = (R.T.st k).m.pc := congrArg Prod.fst (stop l' hl' (g2 l' hl'))
        have hat := c.atOp
        rw [hpc, hl'] at hat
        have hlab : c.op = .Label l' := (Option.some.inj hat).symm
        by_cases hh : HandlerClobArr P R.T.st k
        · have hlt_a : e < arr P R.T.st k := by
            by_contra h
            exact hno (arr P R.T.st k) (show _ ≤ e by omega) (by rw [hC]; exact ⟨hcut, rfl⟩)
          exact .inr (.inl ⟨hh, hlt_a, .inl ⟨l', hlab⟩⟩)
        · have h01 : arr P R.T.st k ≤ 1 := by
            unfold arr
            rw [ite_eq_right fun h' => hh h'.2.2]
            split <;> omega
          have hlt1 : e < arr P R.T.st k := by
            by_contra h
            exact hno (arr P R.T.st k) (show _ ≤ e by omega) (by rw [hC]; exact ⟨hcut, rfl⟩)
          exact .inl ⟨fun _ a ha => label_end I ha hlab hc,
            by rw [hC]; exact ⟨hcut, show e + 1 = arr P R.T.st k by omega⟩, .inl ⟨l', hlab, hpc⟩⟩
      · have hz0 := I.at_zero h0
        by_cases he0 : e = 0
        · exfalso
          rcases pos c hc he0 with h | h | ⟨hE, -⟩ | ⟨hCl, -⟩ | h
          · omega
          · omega
          · exact absurd hE ne.1
          · exact absurd hCl hcl0
          · have := tl h
            omega
        · by_cases hh : HandlerClobArr P R.T.st k
          · have hlt_a : e < arr P R.T.st k := by
              by_contra h
              exact hno (arr P R.T.st k) (show _ ≤ e by omega) (by rw [hC]; exact ⟨hcut, rfl⟩)
            exact .inr (.inl ⟨hh, hlt_a, .inr ⟨by omega, ne.1, hcl0, fun h => by have := tl h; omega⟩⟩)
          · exfalso
            have h01 : arr P R.T.st k ≤ 1 := by
              unfold arr
              rw [ite_eq_right fun h' => hh h'.2.2]
              split <;> omega
            have hlt1 : e < arr P R.T.st k := by
              by_contra h
              exact hno (arr P R.T.st k) (show _ ≤ e by omega) (by rw [hC]; exact ⟨hcut, rfl⟩)
            omega
      · exfalso
        obtain ⟨⟨-, -, _, _, -, -, h3, h4⟩, ⟨-, hp', -⟩ | ⟨-, hp', -⟩⟩ := tl
        · obtain ⟨l', hl'⟩ := g1 (by omega)
          rw [hp', h3] at hl'
          cases hl'
        · obtain ⟨l', hl'⟩ := g1 (by omega)
          rw [hp', h4] at hl'
          cases hl'
      · rcases ed.1 with hEd | hCl
        · have hcut1 : R.Cut (k, e + 1) := by
            by_cases he0 : e = 0
            · rcases pos c hc he0 with h | h | ⟨-, h1⟩ | ⟨hCl', -⟩ | h
              · omega
              · have hlt : c.pB.steps.val.length < y.2.2.1.step.val := by
                  have hdone := hEd.1
                  obtain ⟨-, ⟨cond, l, hop⟩, b, hb, hk⟩ := hEd
                  have lo : c.pB.steps.val.length ≤ y.2.2.1.step.val := by
                    obtain ⟨lo, -⟩ := BeamcProofs.RouteB.Checker.EmptyInner.pushed_step I
                      (fun _ _ hr => by rw [hdone] at hr; cases hr)
                      (List.getElem?_eq_getElem (I.lt hc)) hc
                    exact lo
                  obtain ⟨-, _, ks, _, _, hl, -, hj, -⟩ := BeamcProofs.CertCheck.JccSteps.jcc_end c hop lo hb hk
                  rcases hl with ⟨-, -, _, _, _, rfl | rfl⟩ | ⟨_, -, _, _, _, _, _, rfl⟩ <;>
                    simp only [List.length_cons, List.length_nil] at hj <;> omega
                omega
              · exact h1
              · obtain ⟨-, -, b, hb, hkb⟩ := hEd
                obtain ⟨-, -, -, b', _, hb', hkb', -⟩ := hCl'
                rw [hb] at hb'; cases hb'; rw [hkb] at hkb'; cases hkb'
              · obtain ⟨-, ⟨cond, l, hop⟩, -⟩ := hEd
                exact (h.2.1.ne_jcc cond l hop).elim
            · exact (pos2 c hc he0 (hno e (Nat.le_refl e))).2.1 hEd
          exact .inl ⟨fun _ a ha => edge_end I ha hEd hc, hcut1, .inr ⟨d, ed⟩⟩
        · exact absurd hCl hcl0
    · -- off the cut points only the next call's empty first step is left
      left
      rw [arr_off hcut, Nat.zero_add] at he'
      obtain ⟨hl, h0⟩ := leads he'
      have nc : ∀ a, ¬ R.Cut (k, a) := fun a h => by
        rw [hC] at h
        exact hcut h.1
      have lc : LeadCall c := by
        rcases arm with ⟨hab, -, -⟩ | tl | ed
        · exact lead_call fn hops abs hnd htr hg hfg hs I hc (.inr hcut) hab hl
        · exact (tail_noLeads (mabi := mabi) F.code
            (fun j hj => ⟨R.T.ev j, R.T.step j fun n hn => hj n hn⟩) hfg tl hl).elim
        · have hat := (edgeAt_atCut F hg hs I hfg hc ed).1
          exact absurd ⟨hat, stubB hat⟩ hcut
      refine ⟨lc, ?_, nc _⟩
      rcases pos c hc h0 with h | h | ⟨-, h1⟩ | ⟨-, h2⟩ | h
      · omega
      · exact h
      · exact (nc (e + 1) h1).elim
      · exact (nc (e + 2) h2).elim
      · exact (lead_notTail lc h).elim

variable {eC : Nat → BitVec 64} {pin : EntryPin} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm}
  {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa} {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
      {π π' : Nat → Nat}
  {σs : FullMachine.State World}
  (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs (R.T.st k))
  (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i (k, e)) (same : ∀ j < i, π' j = π j)
include hI ep same

/-- **A path that goes on over an empty step** stays in the call, past its first step, and `(k, e + 1)` is no cut
point: at one the path would end. -/
theorem empty_next {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr)
    (nha : ¬ (e < arr P R.T.st k ∧ HandlerClobArr P R.T.st k))
    (ncl : ∀ n ch cl, tr[i]? = some (n, ch) → (P.W g).C ci n = some cl → ¬ HandlerClobStep (P.W g) cl n) :
    ¬ R.Cut (k, e + 1) ∧ ∃ (hs : ci.val < (P.X g).segs.val.length) (n ch n' ch' : Nat)
      (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep),
      tr[i]? = some (n, ch) ∧ tr[i + 1]? = some (n', ch') ∧ (P.W g).C ci n = some cl ∧ LeadCall cl ∧
      n = cl.pB.steps.val.length ∧ (P.X g).segs.val[ci.val].steps.val[n]? = some a ∧ n' = a.next.val ∧ n < n' ∧
      (P.W g).C ci n' = some cl ∧ (P.X g).segs.val[ci.val].steps.val.length ≤ opt_verify.seg.NONE.val ∧
      ¬ EdgeStep (P.W g) cl n' := by
  obtain ⟨hcc, hA, ht, hlt, hch⟩ := hr
  have hp : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
    ⟨hcc, hA, ht, by omega, fun j hj => (hch j (by omega)).trans (same j hj)⟩
  obtain ⟨y, ch, hpc, hstep⟩ := at_inv hI hp
  obtain ⟨cl, hc, h⟩ := empty_call fn hops hB hC hE abs hnd htr hg CL stubB sf trav he hcc ht hstep hpc
    (fun cl hc h0 => (ep pi ci ar0 w0 tr hp _ ch cl hstep hc).1 (.inl h0))
    (fun cl hc he0 hnc => (ep pi ci ar0 w0 tr hp _ ch cl hstep hc).2.2.1 he0 hnc)
  obtain ⟨-, hs, _, _, -, I, -⟩ := hpc
  obtain ⟨_, _, r⟩ := ht
  obtain ⟨⟨n', ch'⟩, h'⟩ : ∃ q, tr[i + 1]? = some q := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨a, ha, h1⟩ := armRun_succ r hstep h'
  have nE : a.kind ≠ .End := by
    rcases h1 with ⟨h1, -⟩ | ⟨cd, t, e, hk, -⟩
    · exact h1
    · rw [hk]; simp
  rcases h with ⟨lc, hn, nc⟩ | ⟨h, -⟩ | hh | ⟨hCl, -⟩
  · obtain ⟨nb, hnx⟩ := lead_stays I lc ha hc hn
    rcases h1 with ⟨-, -, rfl⟩ | ⟨cd, t, e, hk, -⟩
    swap
    · exact absurd hk (nb _ _ _)
    have lt : y.2.2.1.step.val < a.next.val := by
      refine (sf ci hs _ _ ha).1 ?_
      generalize a.kind = k at nE nb
      cases k with
      | End => exact absurd rfl nE
      | Branch x y z => exact absurd rfl (nb _ _ _)
      | Float => exact .inr rfl
      | _ => exact .inl trivial
    obtain ⟨a', ha'⟩ := armRun_step r h'
    obtain ⟨c', hc', -⟩ := I.get _ _ ha'
    obtain ⟨rfl, ne⟩ := hnx c' hc'
    exact ⟨nc, hs, _, ch, _, ch', c', a, hstep, h', hc, lc, hn, ha, rfl, lt, hc', I.cap, ne⟩
  · exact absurd (h hs a ha) nE
  · exact absurd ⟨hh.2.1, hh.1⟩ nha
  · exact absurd hCl (ncl _ ch cl hstep hc)

/-- **`EmptyPos` after an empty step** before the path's end (`StepHop`, `StepW`). -/
theorem emptyPos_empty
    (nha : ¬ (e < arr P R.T.st k ∧ HandlerClobArr P R.T.st k))
    (ncl : ∀ pi ci ar0 w0 tr, RunAt (P.X g) c π' i pi ci ar0 w0 tr → ∀ n ch cl,
      tr[i]? = some (n, ch) → (P.W g).C ci n = some cl → ¬ HandlerClobStep (P.W g) cl n) :
    EmptyPos (P.X g) (P.W g) R.Cut c π' (i + 1) (k, e + 1) := by
  intro pi ci ar0 w0 tr hr n' ch' cl h' hc'
  obtain ⟨nc, hs, n, ch, n1, ch1, c1, a, -, h1, -, lc, hn, -, -, lt, hc1, -, ne⟩ :=
    empty_next fn hops hB hC hE abs hnd htr hg CL stubB sf trav he hI ep same hr nha (ncl pi ci ar0 w0 tr hr)
  rw [h1] at h'
  cases h'
  rw [hc1] at hc'
  cases hc'
  refine ⟨fun h => ?_, fun h => absurd h (Nat.succ_ne_zero e), fun _ _ => ⟨fun h => by omega, fun hE => absurd hE ne, fun hCl => ?_⟩, fun he1 _ hc2 => ?_⟩
  · rcases h with h | h
    · exact absurd h (Nat.succ_ne_zero e)
    · exact absurd h nc
  · obtain ⟨hdone, ⟨cond, l, hop⟩, hj, b, b', hb, hkb, hb', hkb'⟩ := hCl
    rcases lc with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, _, sb, h0, hst⟩
    · rw [hop] at h0; cases h0
    · rw [hop] at h0; cases h0
    · rw [hop] at h0; cases h0
    · rw [hop] at h0; cases h0
      obtain ⟨-, _, ks, _, _, hl, hk1, -, -⟩ := BeamcProofs.CertCheck.JccSteps.jcc_end cl hop
        (by omega : cl.pB.steps.val.length ≤ n' + 1) hb' hkb'
      rcases hl with ⟨hn0, -, -⟩ | ⟨sb', -, -, sp0, roots0, lv0, room0, rfl⟩
      · rw [hst] at hn0; cases Result.ok_injective hn0
      · obtain ⟨m, hm1, hkm⟩ := BeamcProofs.RouteB.Checker.EventTgt.kind_at (by omega : cl.pB.steps.val.length ≤ n') hb hk1
        have hm_eq : m = 1 := by omega
        subst hm_eq
        simp [hkb] at hkm
  · exfalso
    rw [hC] at hc2
    have h_arr2 : arr P R.T.st k = 2 := hc2.2.symm
    have h_arr2' := h_arr2
    unfold arr at h_arr2
    by_cases hcond : Cut P R.T.st k ∧ ¬ InProp P R.T.st k ∧ HandlerClobArr P R.T.st k
    · exact nha ⟨by rw [h_arr2']; omega, hcond.2.2⟩
    · rw [ite_eq_right hcond] at h_arr2; split at h_arr2 <;> omega

/-- **P4's selection at an empty step**: the walk's next step is of the same call, no tail resolver's and past no cut
edge. `T` is not read there. -/
theorem tgtSel_empty {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c π' i pi ci ar0 w0 tr) (hs : ci.val < (P.X g).segs.val.length)
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits) {choices : Slice U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val] choices y y') {mabi' : MachEv.Abi}
    (T : MTrace (P.X g) mabi') (pin' : EntryPin) (k' : Nat × Nat)
    (nha : ¬ (e < arr P R.T.st k ∧ HandlerClobArr P R.T.st k))
    (ncl : ∀ n ch cl, tr[i]? = some (n, ch) → (P.W g).C ci n = some cl → ¬ HandlerClobStep (P.W g) cl n) :
    TgtSel (P.X g) (P.W g) T R.E pin' ci (k, e) k' y y' := by
  intro hry
  refine ⟨fun _ => ?_, fun h => absurd h (Nat.ne_of_lt he)⟩
  obtain ⟨-, _, n, ch, n', ch', cl, a, h1, -, hc, lc, hn, ha, rfl, -, hc', cap, ne⟩ :=
    empty_next fn hops hB hC hE abs hnd htr hg CL stubB sf trav he hI ep same hr nha ncl
  obtain ⟨stp, hs1, hn1⟩ := iter_silent_next hi hry
  obtain rfl : y.2.2.1.step.val = n := by
    rcases step_of_trace hT hr.2.2.1 (BeamcProofs.RouteB.Checker.Walk.iter_running hi) with ⟨ch1, h⟩ | h
    · rw [h1] at h
      exact (congrArg Prod.fst (Option.some.inj h)).symm
    · have := (List.getElem?_eq_some_iff.mp hs1).1
      omega
  rw [ha] at hs1
  cases hs1
  refine ⟨fun c0 h0 => ?_, fun c0 h0 => ?_⟩ <;> rw [hc] at h0 <;> cases h0
  · rw [hn1]
    exact hc'
  · exact ⟨lead_notTail lc, by rw [hn]; exact lead_notEdge lc,
      fun hCl => absurd hCl (ncl _ ch cl h1 hc),
      fun _ => by rw [hn1]; exact ne,
      fun _ hCl => by
        obtain ⟨-, ⟨cond, l, hop⟩, hj, b, b', hb, hkb, hb', hkb'⟩ := hCl
        rcases lc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨cond0, l0, sb, h, hst⟩
        · rw [hop] at h; cases h
        · rw [hop] at h; cases h
        · rw [hop] at h; cases h
        · rw [hop] at h; cases h
          obtain ⟨_, _, ks, _, _, hl, hk1, hj_eq, -⟩ :=
            BeamcProofs.CertCheck.JccSteps.jcc_end cl hop (by omega) hb' hkb'
          rcases hl with ⟨hnone, -, -⟩ | ⟨_, -, -, sp0, roots0, lv0, room0, rfl⟩
          · cases Result.ok_injective (hst.symm.trans hnone)
          · have hk_get : (BeamcProofs.CertCheck.JccSteps.kinds cl.pA)[y'.2.2.1.step.val]? = some b.kind := by
              unfold BeamcProofs.CertCheck.JccSteps.kinds
              rw [List.getElem?_map, hb, Option.map_some]
            rw [hk1, List.getElem?_append_right (by rw [BeamcProofs.CertCheck.JccSteps.kinds_length]; omega)] at hk_get
            rw [BeamcProofs.CertCheck.JccSteps.kinds_length, show y'.2.2.1.step.val - cl.pB.steps.val.length = 1 by omega] at hk_get
            simp [hkb] at hk_get⟩

end Run

end BeamcProofs.RouteB.Checker.EmptySel
