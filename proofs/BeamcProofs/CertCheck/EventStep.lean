import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.ExcVn
import BeamcProofs.CertCheck.SrcBarPart
import BeamcProofs.CertCheck.CutEventBarrier
import BeamcProofs.CertCheck.PendBifCmp
import BeamcProofs.CertCheck.FrameKept
import BeamcProofs.CertCheck.ZonesDrop
import BeamcProofs.CertCheck.MovedRec
import BeamcProofs.CertCheck.CmpOperands

/-!
# The events of the cut walk, put together (EVENT-STEP; LV)

* `invBody_event_gc`: a `Gc` event (a collection step or `B_BIFCMP`), from the target's valuation in the new
  epoch (`GcTgt`) and `srcPart_gc`.
* `pend_gc_step`: the pending results stay out of the state at a collection step.
* `gcTgt_step`, `gcTgt_bifcmp`: `GcTgt` at the two steps, from the machine's half.
* `invBody_event_barrier`: a barrier, from its source half (`srcPart_barrier`) and its target half (`BarTgt`).
* `invBody_event`: every event, from the premises of the one that happened.
* `event_cases`: an accepted event that restarts the walk is a barrier, a collection or a branch: a path's
  end does not restart it, and a produced segment has no failure test.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.CmpProphecyRun (slotOf)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Cut.Word (ArOK)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **The target's half of a `Gc` event**: the walk's valuation before it (`Vo`: `ValOf`, what `InvBody` knows of
its value map and pins) gives one of the epoch it opens, with the same value meanings, the pending
results' pins, and the word of a tail BIF's result while it is alive. The entry words after it are `entryCsr'`: a
collection moves the caller's roots in the callee-saved registers' homes (CSR-PHYSREG-ROOT). -/
def GcTgt (Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop)
    (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (W : SegCalls) (ci : Std.Usize)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin, Vo vn npin → CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ∃ Zn' npin', CohAtP (CutEnvV X entryCsr' pin ma Zn' npin' y' ps') Zn' (Reads.ofState (seen X W ci σt' y').m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma vn npin' ps'.lits (y'.1, y'.2.1) ∧
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
        (∀ x, Pend ps' x → (∀ j, y.1.nodes.val[x]? ≠ some (.Fresh j)) → npin' x = npin x) ∧
      (∀ (r : Std.U32) v, (∃ f, y'.1.nodes.val[r.val]? = some (.Fresh f)) → AliveNode ps' y'.2.1.epoch.val r →
        LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin r v →
        LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin' r v) ∧
      (y'.2.1.epoch ∉ ps'.gc_epochs.val → ∀ m m', ma y.2.1.epoch.val = some m → ma y'.2.1.epoch.val = some m' →
        (∀ x w, npin x = some w → npin' x = some w) ∧
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ∧
        (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) m).Le
          (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') m'))

/-- **The names of moved values over an event that opens an epoch** (MOVED-OK; proved in `MovedCrossOf.lean`): the epoch behind it
closes at the walk's valuation there, and each name the collection gave represents what its old word did, in the register
that holds it. Asked where every register's node of the new state is pinned; `vn'`: the value map the walk goes on
with (`excVn` at a call). -/
def MovedCross (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin vn' Zn' npin',
    ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT vn npin →
    CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
      (y.1, y.2.1) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
    CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin' y' ps') Zn' (Reads.ofState (seen X W ci σt' y').m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn' npin' ps'.lits
      (y'.1, y'.2.1) →
    (∀ r x, RegHolds y'.2.1 r x → ∃ b, npin' x = some b) →
    (∀ e ∈ y'.2.1.mem.val, y'.2.1.mem_facts.val = y'.2.1.mem.val.length →
      e.2.1 = 8#u8 → BeamcProofs.CertCheck.HomesSp.SpTerm (wArena y'.1) e.1.val →
      ∃ b, npin' e.2.2.val = some b) →
    (hcp : CurPinned psT y.2.1 npin) →
    (y'.2.1.epoch ∉ ps'.gc_epochs.val ∨
        BeamcProofs.CertCheck.MovedWords.isNcBar ps' y'.2.1.epoch.val →
      ∀ m m', ma pi ar0 w0 y.2.1.epoch.val = some m →
      ma pi ar0 w0 y'.2.1.epoch.val = some m' → (∀ x w, npin x = some w → npin' x = some w) ∧
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ∧
      (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) m).Le
        (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') m')) →
    MovedInv X pi ci ar0 w0 vn y'.1 y'.2.1.moved.val y'.2.1.epoch npin'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0)

open Classical in
/-- The pins `npin`, and the word of its register at any other node a register holds. -/
noncomputable def holdPin (npin : Nat → Option (BitVec 64)) (st : certcheck_mach.MState) (R : Reads) (x : Nat) :
    Option (BitVec 64) :=
  (npin x).or (if h : ∃ r, RegHolds st r x then some (R.reg (Classical.choose h)) else none)

theorem holdPin_of {npin : Nat → Option (BitVec 64)} {st : certcheck_mach.MState} {R : Reads} {x : Nat} {w : BitVec 64}
    (h : npin x = some w) : holdPin npin st R x = some w := by
  simp only [holdPin, h, Option.some_or]

theorem holdPin_held {npin : Nat → Option (BitVec 64)} {st : certcheck_mach.MState} {R : Reads} {r x : Nat}
    (h : RegHolds st r x) : ∃ b, holdPin npin st R x = some b := by
  rcases e : npin x with _ | w
  · have hr : ∃ r, RegHolds st r x := ⟨r, h⟩
    refine ⟨R.reg (Classical.choose hr), ?_⟩
    simp only [holdPin, e, Option.none_or]
    rw [dif_pos hr]
  · exact ⟨w, holdPin_of e⟩

/-- Each pin `holdPin` adds is forced. -/
theorem holdPin_forced {npin : Nat → Option (BitVec 64)} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {R : Reads} {Zn : BeamcProofs.CertCheck.Region.Zones}
    (bl : BeamcProofs.CertCheck.SubstState.Below (ar, st)) (x : Nat) (w : BitVec 64) (h : holdPin npin st R x = some w) :
    npin x = some w ∨ BeamcProofs.CertCheck.Walk.Forced Zn R (ar, st) x w := by
  rcases e : npin x with _ | w0
  · right
    simp only [holdPin, e, Option.none_or] at h
    split at h
    · rename_i hr
      have hs := Classical.choose_spec hr
      cases h
      exact ⟨bl.2.1 _ _ hs, fun E ρ φ hc => (hc.hm.regs _ _ hs).symm⟩
    · cases h
  · rw [holdPin_of e] at h
    exact .inl h

/-- Evaluate a stack-address node (`SpTerm`) from `spEntry = sp` alone. -/
noncomputable def evalSp (sp : BitVec 64) (A : BeamcProofs.SsaSym.W.WArena) (x : Nat) : BitVec 64 :=
  match A[x]? with
  | some .SpEntry => sp
  | some (.Imm c) => BitVec.ofNat 64 c.val
  | some (.Add a b) =>
    if _ : a.val < x ∧ b.val < x then evalSp sp A a.val + evalSp sp A b.val else 0#64
  | some (.Sub a b) =>
    if _ : a.val < x ∧ b.val < x then evalSp sp A a.val - evalSp sp A b.val else 0#64
  | _ => 0#64
termination_by x

theorem evalSp_eq {A : BeamcProofs.SsaSym.W.WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A)
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    (pv : BeamcProofs.RouteB.Checker.MachInv.PathVal A E ρ) {sp : BitVec 64} (hsp : E.spEntry = sp) :
    ∀ x, BeamcProofs.CertCheck.HomesSp.SpTerm A x → evalSp sp A x = ρ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro ht
    obtain ⟨w, hw, hs⟩ := ht x .refl
    cases w <;> simp [BeamcProofs.CertCheck.HomesSp.SpAddrNode] at hs
    · rw [evalSp, hw]; simpa using (pv.imm x _ hw).symm
    · rw [evalSp, hw]; simpa [hsp] using (pv.spEntry x hw).symm
    · rename_i a b
      have hwf := wf x _ hw
      have ha : a.val < x := hwf.1
      have hb : b.val < x := hwf.2
      have hta : BeamcProofs.CertCheck.HomesSp.SpTerm A a.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      have htb : BeamcProofs.CertCheck.HomesSp.SpTerm A b.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      rw [evalSp, hw]; dsimp only; rw [dite_eq_left ⟨ha, hb⟩, ih a.val ha hta, ih b.val hb htb]
      exact (pv.add x a b hw).symm
    · rename_i a b
      have hwf := wf x _ hw
      have ha : a.val < x := hwf.1
      have hb : b.val < x := hwf.2
      have hta : BeamcProofs.CertCheck.HomesSp.SpTerm A a.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, a, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      have htb : BeamcProofs.CertCheck.HomesSp.SpTerm A b.val := fun y hy =>
        ht y (.head ⟨_, hw, rfl, b, by simp [BeamcProofs.CertCheck.EvalStable.kidsW], rfl⟩ hy)
      rw [evalSp, hw]; dsimp only; rw [dite_eq_left ⟨ha, hb⟩, ih a.val ha hta, ih b.val hb htb]
      exact (pv.sub x a b hw).symm

open Classical in
/-- Also pin every 8-byte `SpTerm` memory slot in `st.mem` to its memory word at `evalSp sp`
when `st.mem_facts = st.mem.len` (so every entry holds in `R.mem`). -/
noncomputable def pinSlots (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (R : Reads) (sp : BitVec 64) (npin : Nat → Option (BitVec 64)) (x : Nat) : Option (BitVec 64) :=
  (npin x).or
    (if h : st.mem_facts.val = st.mem.val.length ∧
        ∃ e ∈ st.mem.val, e.2.1 = 8#u8 ∧ BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e.1.val ∧
        e.2.2.val = x then
      some (R.mem.read64 (evalSp sp (wArena ar) (Classical.choose h.2).1.val))
    else none)

theorem pinSlots_of {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {R : Reads} {sp : BitVec 64} {npin : Nat → Option (BitVec 64)} {x : Nat} {w : BitVec 64}
    (h : npin x = some w) : pinSlots ar st R sp npin x = some w := by
  simp only [pinSlots, h, Option.some_or]

theorem pinSlots_mem_held {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {R : Reads} {sp : BitVec 64} {npin : Nat → Option (BitVec 64)} {e : U32 × U8 × U32}
    (he : e ∈ st.mem.val) (hfac : st.mem_facts.val = st.mem.val.length) (h8 : e.2.1 = 8#u8)
    (hsp : BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e.1.val) :
    ∃ b, pinSlots ar st R sp npin e.2.2.val = some b := by
  rcases h0 : npin e.2.2.val with _ | w
  · have hex : st.mem_facts.val = st.mem.val.length ∧
        ∃ e' ∈ st.mem.val, e'.2.1 = 8#u8 ∧ BeamcProofs.CertCheck.HomesSp.SpTerm (wArena ar) e'.1.val ∧
        e'.2.2.val = e.2.2.val := ⟨hfac, e, he, h8, hsp, rfl⟩
    refine ⟨R.mem.read64 (evalSp sp (wArena ar) (Classical.choose hex.2).1.val), ?_⟩
    simp only [pinSlots, h0, Option.none_or, dite_eq_left hex]
  · exact ⟨w, pinSlots_of h0⟩

/-- Writing back the words memory already holds leaves it unchanged. -/
theorem applyWrites_self (ρ : Nat → BitVec 64) :
    ∀ (ws : List (U32 × U8 × U32)) (M : BeamcProofs.Sim.Memory),
      (∀ x ∈ ws, M.read64 (ρ x.1.val) = ρ x.2.2.val) →
      BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M ws = M
  | [], _, _ => rfl
  | x :: ws, M, h => by
    show BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ (M.write64 (ρ x.1.val) (ρ x.2.2.val)) ws = M
    rw [← h x (by simp), BeamcProofs.CertCheck.Collect.write64_read64_self]
    exact applyWrites_self ρ ws M (fun y hy => h y (by simp [hy]))

theorem cohAtP_pinSlots {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {sp : BitVec 64}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar))
    (hco : CohAtP P Zn R hv cm ma vn npin lits (ar, st))
    (hspE : ∀ E, P E → E.spEntry = sp) :
    CohAtP P Zn R hv cm ma vn (pinSlots ar st R sp npin) lits (ar, st) := by
  obtain ⟨bl, bm, rb, rl, E, ρ, φ, hc, opq, cov, lt, lrl, vle, cmp, cmE, maE, vnE, pn, hP⟩ := hco
  refine ⟨bl, bm, rb, rl, E, ρ, φ, hc, opq, cov, lt, lrl, vle, cmp, cmE, maE, vnE, ?_, hP⟩
  intro i w hw
  rcases h0 : npin i with _ | w0
  · simp only [pinSlots, h0, Option.none_or] at hw
    split at hw
    · rename_i hex
      obtain ⟨hfac, hmemex⟩ := hex
      obtain ⟨he, h8, hsp, hi⟩ := Classical.choose_spec hmemex
      have hweq : w = R.mem.read64 (evalSp sp (wArena ar) (Classical.choose hmemex).1.val) :=
        (Option.some.inj hw).symm
      subst hweq
      obtain ⟨M, hM, hmem⟩ := hc.hm.mem
      have hfacts := hc.hm.facts.2 M hM
      have hMeq : R.mem = M := by
        rw [hmem]
        refine applyWrites_self ρ st.mem.val M ?_
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact hfacts j hj (by rw [hfac]; exact hj)
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he
      have hr := hfacts j hj (by rw [hfac]; exact hj)
      rw [hj_eq] at hr
      refine ⟨hi ▸ (bm _ he).2, ?_⟩
      have h_eq := evalSp_eq wf hc.pv (hspE E hP) _ hsp
      have hres : ρ (Classical.choose hmemex).2.2.val =
          R.mem.read64 (evalSp sp (wArena ar) (Classical.choose hmemex).1.val) := by
        rw [hMeq, h_eq]; exact hr.symm
      exact (congrArg ρ hi).symm.trans hres
    · cases hw
  · rw [pinSlots_of h0] at hw
    cases hw
    exact pn i _ h0

theorem walkRun_bars_lt (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    (hb0 : ∀ b ∈ ps0.bars.val, b.epoch.val < x0.2.1.epoch.val) {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) :
    BeamcProofs.CertCheck.WalkRecord.Good y →
    ∀ b ∈ ps.bars.val, b.epoch.val < y.2.1.epoch.val := by
  induction h with
  | refl => intro _; exact hb0
  | iter hw hi ih =>
    intro g b hb
    rename_i n' y' z' ps'
    obtain ⟨ay, sy, cy, ey, ry⟩ := y'
    obtain ⟨az, sz, cz, ez, rz⟩ := z'
    have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    dsimp only at hrun
    have hlt := ih (.inl hrun) b hb
    have hle : sy.epoch.val ≤ sz.epoch.val := by
      cases hs : s.steps.val[cy.step.val]? with
      | none =>
        obtain ⟨hsz, _, _⟩ := BeamcProofs.CertCheck.WalkRecord.iter_nostep_bad (hrun ▸ hi) hs
        rw [hsz]
      | some stp =>
        have nobad : rz = false → ∀ k, ez ≠ certcheck_mach.Ev.Bad k := by
          intro hf k hk
          subst hk
          rcases g with g | g
          · simp only at g; rw [g] at hf; cases hf
          · exact BeamcProofs.CertCheck.CutEndLabel.body_bad (hrun ▸ hi) hf (g k rfl)
        rcases BeamcProofs.CertCheck.WalkEpoch.iter_epoch R s choices stp (hrun ▸ hi) hs nobad with
          ⟨heq, _⟩ | ⟨_, hinc⟩
        · rw [heq]
        · exact Nat.le_of_lt (by rw [hinc]; exact Nat.lt_succ_self _)
    exact Nat.lt_of_lt_of_le hlt hle
  | @event _ ar' st' cur' ev' ps' ar2' st2' ps1' cur2' _ hte ih =>
    intro _ b hb
    have g' : BeamcProofs.CertCheck.WalkRecord.Good (ar', st', cur', ev', false) :=
      .inr (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte rfl)
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R hte with
    | same _ _ he hp1 =>
      rw [hp1] at hb; dsimp only; rw [he]; exact ih g' b hb
    | lit _ _ _ _ _ he _ _ _ hbars _ =>
      rw [hbars] at hb; dsimp only; rw [he]; exact ih g' b hb
    | gc _ _ _ _ he _ _ _ hbars _ _ =>
      rw [hbars] at hb; dsimp only; rw [he]; exact ih g' b hb
    | barrier _ _ _ _ he _ _ _ hbars _ _ _ =>
      rw [hbars] at hb
      rcases List.mem_append.mp hb with h1 | h2
      · exact Nat.lt_trans (ih g' b h1) (by dsimp only; omega)
      · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega

/-- A `Fresh` node in `ar` is not a value node in `wArena ar`. -/
private theorem fresh_not_value {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : Nat} {k : Std.U32}
    (h : ar.nodes.val[x]? = some (.Fresh k)) :
    ((wArena ar)[x]?.any BeamcProofs.SsaSym.W.isValueNode) = false := by
  have hw : (wArena ar)[x]? = some (.Fresh k) := by
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain h (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])]
    rfl
  simp [hw, BeamcProofs.SsaSym.W.isValueNode]

/-- `gc_boundary` preserves `NodeFacts` when the arena does not overflow and pre-GC moved entries are
from epochs `≤ st.epoch`: entries carried by `carry_known_moved` land only on fresh nodes. -/
private theorem nodeFacts_of_boundary_fields (R : Reads) {ar ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 st2 : certcheck_mach.MState} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {carry : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {v : alloc.vec.Vec (Std.U32 × Std.U32)} {G : alloc.vec.Vec (Std.U32 × Std.U64)}
    {Z : alloc.vec.Vec (Std.U32 × Std.I64)} {Mv : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)}
    {Pa : alloc.vec.Vec certcheck_mach.Past}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (hst2_tags : st2.tags = G) (hst2_sizes : st2.sizes = Z)
    (recd : BeamcProofs.CertCheck.ApplyGcSpec.Recorded st1 v.val roots Mv Pa
      (fun m => BeamcProofs.CertCheck.ApplyGcSpec.SlotNameOf R ar1 st1 roots carry.val m ar2))
    (ch : BeamcProofs.CertCheck.Walk.Chain R ⟨alloc.vec.Vec.new _⟩ (ar, st) (ar1, st1))
    (hep1 : st1.epoch = st.epoch)
    (hcar : ∀ e ∈ carry.val, BeamcProofs.CertCheck.ApplyGcSpec.CarryOK R ar1 st1 en roots e ar2)
    (fg : BeamcProofs.CertCheck.ApplyGc.FreshGrow ar1 ar2)
    (hreg : ∀ j (hj : j < st1.regs.val.length) (hj' : j < v.val.length),
      BeamcProofs.CertCheck.ApplyGc.RegOK ar1 ar2 st1.epoch.val st1 en roots saved st1.regs.val[j] v.val[j])
    (hG : ∀ e ∈ G.val, (e ∈ st1.tags.val ∧ BeamcProofs.CertCheck.ApplyGc.Held ar2 st1.epoch.val (BeamcProofs.CertCheck.ApplyGc.ubS st1) v.val carry.val e.1) ∨
      ∃ ep' w sz, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, e.2, sz) ∈ known.val) ∧
        e.2 ≠ core.num.U64.MAX)
    (hZ : ∀ e ∈ Z.val, (e ∈ st1.sizes.val ∧ BeamcProofs.CertCheck.ApplyGc.RootHeld ar2 roots v.val carry.val e.1) ∨
      ∃ ep' w tag, ep'.val = st1.epoch.val + 1 ∧ (ep', w, e.1) ∈ Mv.val ∧
        (∃ known, certcheck_mach.known_terms ar st = ok known ∧ (w, tag, e.2) ∈ known.val) ∧
        e.2 > 1#i64)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st vn)
    (hno2 : ar2.overflow = false) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn := by
  have eh1 := BeamcProofs.CertCheck.TagsWalk.step_facts (a := (ar, st)) (b := (ar1, st1)) ch.1
  have pre01 : ar.nodes.val <+: ar1.nodes.val := ch.1.1.1
  have pre : ar.nodes.val <+: ar2.nodes.val := pre01.trans fg.1
  have hno1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨fg.1, fg.2.1⟩ hno2
  have bm1 : BeamcProofs.CertCheck.SegStep.BelowM (ar1, st1) := BeamcProofs.CertCheck.Walk.belowM_mono ch.1 bm
  have fresh_of_new_mv : ∀ {ep' w t}, ep'.val = st1.epoch.val + 1 → (ep', w, t) ∈ Mv.val →
      ∃ k, ar2.nodes.val[t.val]? = some (.Fresh k) := by
    intro ep' w t hep' hm
    obtain ⟨-, nw, hnw, hall⟩ := recd
    rw [hnw] at hm
    rcases List.mem_append.mp hm with hold | hnew
    · have hle := hMv (ep', w, t) (by rw [← eh1.2.1]; exact hold)
      dsimp only at hle
      rw [hep1] at hep'; omega
    · rcases hall (ep', w, t) hnew with hnm | hsm
      · obtain ⟨-, hne, j, hj, hj', h1, h2, -⟩ := hnm
        have hr := hreg j hj hj'
        rcases hr.2 with ⟨heq, -⟩ | hr2
        · exfalso; exact hne (h1.symm.trans (heq.symm.trans h2))
        · dsimp only at h2; rw [← h2]; exact (hr2 hno2).2
      · obtain ⟨-, -, -, hge, u, hu, -, hmem⟩ := hsm
        rcases hcar _ hmem with hc1 | hc2 | hc3 | ⟨-, -, -, -, hfr⟩
        · obtain ⟨e', he', heq, -⟩ := hc1.2.2.1 hno1
          have hlt := (bm1 e' he').2
          rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨r, -, -, hcsr⟩ := hc2.2.2.1
          have hlt : t.val < ar1.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp (hcsr hno1)).1
            simpa [wArena] using this
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨e', he', heq⟩ := hc3.2.2.2.1 hno1
          have hlt := (bm1 e' he').2
          rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · exact (hfr hno2).2.2
  have oldVal : ∀ (t : Std.U32), t.val < ar.nodes.val.length →
      ((wArena ar2)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ((wArena ar)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
    intro t ht hv
    have hl : t.val < (wArena ar).length := by simpa [wArena] using ht
    rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre)
      (List.getElem?_eq_getElem hl), ← List.getElem?_eq_getElem hl] at hv
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t v hv hvn => ⟨?_, ?_⟩⟩
  · rw [hst2_tags] at he
    rcases hG e he with ⟨h1, -⟩ | ⟨ep', w, sz, hep', hm, -⟩
    · exact lt_of_lt_of_le (nf.tagsIn e (by rw [← eh1.1.1]; exact h1)) pre.length_le
    · obtain ⟨k, hk⟩ := fresh_of_new_mv hep' hm
      exact (List.getElem?_eq_some_iff.mp hk).1
  · rw [hst2_sizes] at he
    rcases hZ e he with ⟨h1, -⟩ | ⟨ep', w, tag, hep', hm, -⟩
    · exact lt_of_lt_of_le (nf.sizesIn e (by rw [← eh1.1.2]; exact h1)) pre.length_le
    · obtain ⟨k, hk⟩ := fresh_of_new_mv hep' hm
      exact (List.getElem?_eq_some_iff.mp hk).1
  · rw [hst2_sizes] at he
    rcases hZ e he with ⟨h1, -⟩ | ⟨-, -, -, -, -, -, hgt⟩
    · exact nf.sizesPos e (by rw [← eh1.1.2]; exact h1)
    · have : (1#i64 : Int) < e.2.val := hgt
      change (1#i64 : Int) ≤ e.2.val; omega
  · rintro e he rfl
    rw [hst2_tags] at he
    rcases hG e he with ⟨h1, -⟩ | ⟨ep', w, sz, hep', hm, -⟩
    · have h1' : e ∈ st.tags.val := by rw [← eh1.1.1]; exact h1
      exact (nf.val e.1 v (oldVal e.1 (nf.tagsIn e h1') hv) hvn).1 e h1' rfl
    · obtain ⟨k, hk⟩ := fresh_of_new_mv hep' hm
      rw [fresh_not_value hk] at hv; cases hv
  · rintro e he rfl
    rw [hst2_sizes] at he
    rcases hZ e he with ⟨h1, -⟩ | ⟨ep', w, tag, hep', hm, -⟩
    · have h1' : e ∈ st.sizes.val := by rw [← eh1.1.2]; exact h1
      exact (nf.val e.1 v (oldVal e.1 (nf.sizesIn e h1') hv) hvn).2 e h1' rfl
    · obtain ⟨k, hk⟩ := fresh_of_new_mv hep' hm
      rw [fresh_not_value hk] at hv; cases hv

/-- `apply_gc` preserves `NodeFacts` when the arena does not overflow and pre-GC moved entries are
from epochs `≤ st.epoch`: entries carried by `carry_known_moved` land only on fresh nodes. -/
private theorem nodeFacts_of_applyGc (R : Reads) {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st stF : certcheck_mach.MState} {roots kept : Slice opt_verify.seg.Loc} {room : Std.U32}
    {en : Bool} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st vn)
    (hno : arF.overflow = false) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts arF stF vn := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, ⟨-, recd⟩, ch, hep1, -, hcar, fg, -, hreg,
    hG, -, hZ, -, -, -, hfin⟩ := out
  have hno2 : ar2.overflow = false := by
    rcases hfin with ⟨rfl, _⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · exact hno
    · exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1 hno
  have nf2 := nodeFacts_of_boundary_fields R (st2 := st2) (by rw [hst2]; rfl) (by rw [hst2]; rfl)
    recd ch hep1 hcar fg hreg hG hZ hMv bm nf hno2
  rcases hfin with ⟨rfl, rfl⟩ | ⟨-, -, _, _, hg, -, rfl⟩
  · exact nf2
  · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
    exact nf2.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq
      (BeamcProofs.CertCheck.TagsWalk.step_facts hs).1) hs.1.1

/-- `NodeFacts` is preserved across one walk iteration stopping at a `.Gc` event (followed by a
`gc_event_same` step). Factored out so `subst` does not run inside `invBody_event_gc`'s context. -/
private theorem nodeFacts_of_iter_gc (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {k}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (har_eq : ar2 = ar) (hst_eq : st2 = st)
    (hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1))
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn)
    (pre : y.1.nodes.val <+: ar2.nodes.val)
    (hno2 : ar2.overflow = false) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn := by
  rw [har_eq] at pre hno2 ⊢
  rw [hst_eq]
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, ry⟩ := y
  simp only at hr hMvY bm nf pre ⊢
  subst hr
  rcases hs : s.steps.val[cy.step.val]? with _ | stp
  · have he := (BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs).2
    exact nf.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq ⟨by rw [he], by rw [he]⟩) pre
  · rcases BeamcProofs.CertCheck.TagsWalk.iter_facts R s choices stp hi hs
        (fun _ _ h => by cases h) with ⟨-, ⟨-, hfk⟩ | ⟨roots, kept, room, en, -, happ⟩⟩ | ⟨-, _, _, _, hbad, _⟩
    · exact nf.keep hfk pre
    · exact nodeFacts_of_applyGc R happ hMvY bm nf hno2
    · cases hbad

/-- Every non-`Fresh` term in `st2.terms` after a `.Gc` walk step was already in `y.2.1.terms`. -/
private theorem terms_val_of_applyGc (R : Reads) {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st stF : certcheck_mach.MState} {roots kept : Slice opt_verify.seg.Loc} {room : Std.U32}
    {en : Bool}
    (h : certcheck_mach.apply_gc ar st roots kept room en = ok (true, arF, stF))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (hno : arF.overflow = false)
    {w : Std.U32} {v : Std.U32} (hw : w ∈ stF.terms.val)
    (hval : arF.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ⟨alloc.vec.Vec.new _⟩) R h
  obtain ⟨sv, carry, vv, ep, er, T, G, Z, Mv, Pa, C, -, -, hst2, ⟨-, recd⟩, ch, hep1, -, hcar, fg, -, hreg,
    -, hT, -, -, -, -, hfin⟩ := out
  have eh1 := BeamcProofs.CertCheck.TagsWalk.step_facts (a := (ar, st)) (b := (ar1, st1)) ch.1
  have hno2 : ar2.overflow = false := by
    rcases hfin with ⟨rfl, _⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · exact hno
    · exact BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1 hno
  have hno1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨fg.1, fg.2.1⟩ hno2
  have bm1 : BeamcProofs.CertCheck.SegStep.BelowM (ar1, st1) := BeamcProofs.CertCheck.Walk.belowM_mono ch.1 bm
  have hw2 : w ∈ st2.terms.val := by
    rcases hfin with ⟨_, rfl⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · exact hw
    · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
      rwa [hs.2.2.2.2.2.2.2.1] at hw
  have hval_pre : ∀ {k}, ar2.nodes.val[w.val]? = some (.Fresh k) → False := fun hfr => by
    rcases hfin with ⟨rfl, _⟩ | ⟨-, -, _, _, hg, -, rfl⟩
    · rw [hfr] at hval; cases hval
    · have hs := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1
      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? hs.1.1 hfr
      rw [hval] at this; cases this
  rw [hst2] at hw2
  rcases hT w hw2 with ⟨h1, -⟩ | ⟨ep', ww, tag, sz, hep', hm, -⟩
  · rwa [ch.1.2.2.2.2.2.2.2.1] at h1
  · exfalso
    obtain ⟨-, nw, hnw, hall⟩ := recd
    rw [hnw] at hm
    rcases List.mem_append.mp hm with hold | hnew
    · have hle := hMv (ep', ww, w) (by rw [← eh1.2.1]; exact hold)
      dsimp only at hle; rw [hep1] at hep'; omega
    · rcases hall (ep', ww, w) hnew with hnm | hsm
      · obtain ⟨-, hne, j, hj, hj', h1, h2, -⟩ := hnm
        have hr := hreg j hj hj'
        rcases hr.2 with ⟨heq, -⟩ | hr2
        · exact hne (h1.symm.trans (heq.symm.trans h2))
        · dsimp only at h2; rw [← h2] at hval_pre
          obtain ⟨_, hk⟩ := (hr2 hno2).2
          exact hval_pre hk
      · obtain ⟨-, -, -, hge, u, hu, -, hmem⟩ := hsm
        rcases hcar _ hmem with hc1 | hc2 | hc3 | ⟨-, -, -, -, hfr⟩
        · obtain ⟨e', he', heq, -⟩ := hc1.2.2.1 hno1
          have hlt := (bm1 e' he').2; rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨r, -, -, hcsr⟩ := hc2.2.2.1
          have hlt : w.val < ar1.nodes.val.length := by
            have := (List.getElem?_eq_some_iff.mp (hcsr hno1)).1
            simpa [wArena] using this
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨e', he', heq⟩ := hc3.2.2.2.1 hno1
          have hlt := (bm1 e' he').2; rw [heq] at hlt
          exact absurd (Nat.lt_of_lt_of_le hlt (hge hno2)) (Nat.lt_irrefl _)
        · obtain ⟨_, hk⟩ := (hfr hno2).2.2
          exact hval_pre hk

private theorem name_known_terms_val {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} (h : certcheck_mach.name_known ar st = ok st')
    {w v : Std.U32} (hw : w ∈ st'.terms.val) (hval : ar.nodes.val[w.val]? = some (.Val v)) :
    w ∈ st.terms.val := by
  unfold certcheck_mach.name_known at h
  obtain ⟨known, hkt, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hik := BeamcProofs.CertCheck.FinishBarrier.known_terms_is_known hkt
  have hT : ∃ T', (∀ x ∈ T'.val, x ∈ st.terms.val ∨ certcheck_mach.is_known_term ar st x = ok true) ∧
      st' = { st with terms := T' } := by
    unfold certcheck_mach.name_known_loop at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s : certcheck_mach.MState × Std.Usize => ∃ T',
        (∀ x ∈ T'.val, x ∈ st.terms.val ∨ certcheck_mach.is_known_term ar st x = ok true) ∧
        s.1 = { st with terms := T' })
      (fun r : certcheck_mach.MState => ∃ T',
        (∀ x ∈ T'.val, x ∈ st.terms.val ∨ certcheck_mach.is_known_term ar st x = ok true) ∧
        r = { st with terms := T' })
      ?_ ?_ _ _ ⟨st.terms, fun _ hx => .inl hx, rfl⟩ h
    · rintro ⟨s, i⟩ y' ⟨T', hT', hs⟩ step
      unfold certcheck_mach.name_known_loop.body at step; try dsimp only at step
      split at step
      · obtain ⟨⟨ww, tg, sz⟩, hidx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hmem : (ww, tg, sz) ∈ known.val := by rw [← hv.symm]; exact List.getElem_mem hl
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨vv, hbr, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        refine ⟨vv, fun x hx => ?_, by dsimp only at hs ⊢; rw [hs]⟩
        split at hbr
        · have e := Result.ok_injective hbr; subst e
          exact hT' x (by have hs' : s = { st with terms := T' } := hs; rw [hs'] at hx; exact hx)
        · rw [BeamcProofs.Ssa.push_ok _ _ _ hbr] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hT' x (by have hs' : s = { st with terms := T' } := hs; rw [hs'] at hx; exact hx)
          · rw [List.mem_singleton] at hx; subst hx; exact .inr (hik (x, tg, sz) hmem)
      · cases Result.ok_injective step
    · rintro ⟨s, i⟩ y' ⟨T', hT', hs⟩ step
      unfold certcheck_mach.name_known_loop.body at step; try dsimp only at step
      split at step
      · obtain ⟨⟨ww, _, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨vv, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step
        exact ⟨T', hT', hs⟩
  obtain ⟨T', hT', rfl⟩ := hT
  rcases hT' w hw with h0 | hkw
  · exact h0
  · rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hkw).2 with h0 | hf | hi | hl
    · exact h0
    · exfalso; obtain ⟨_, _, _, hld, -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf
      rw [hval] at hld; cases hld
    · exfalso
      unfold certcheck_mach.is_immediate_term at hi
      obtain ⟨n, hn, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
      have hn' := BeamcProofs.CertCheck.ArenaOk.get_ok hn
      rw [hval] at hn'; cases hn'
      cases Result.ok_injective hi
    · exfalso; obtain ⟨_, hlit⟩ := BeamcProofs.CertCheck.CmpOperands.literal_leaf hl
      rw [hval] at hlit; cases hlit

private theorem apply_writes_loop1_terms {st1 st2 : certcheck_mach.MState}
    {ws : Slice opt_verify.seg.Write} {vals addrs : alloc.vec.Vec Std.U32} {ok1 : Bool} {i : Std.Usize}
    (h : certcheck_mach.apply_writes_loop1 st1 ws vals addrs ok1 i = ok st2) :
    st2.terms = st1.terms := by
  unfold certcheck_mach.apply_writes_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : certcheck_mach.MState × Std.Usize => x.1.terms = st1.terms)
    (fun st => st.terms = st1.terms) ?_ ?_ _ _ rfl h
  · rintro ⟨s, j⟩ y' ht step
    unfold certcheck_mach.apply_writes_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · obtain ⟨w, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨s3, hs3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have hts : s3.terms = s.terms := by
          cases hloc : w.loc with
          | Reg rr =>
            rw [hloc] at hs3; simp only at hs3
            obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            unfold certcheck_mach.reg_set at hreg
            obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
            try dsimp only at hreg
            split at hreg
            · obtain ⟨⟨k, _⟩, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
              change (if k = _ then _ else _) = _ at hreg
              split at hreg
              · obtain ⟨⟨⟨_, _⟩, _⟩, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
                rw [← Result.ok_injective hreg]
              · obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
                rw [← Result.ok_injective hreg]
            · obtain ⟨_, -, hreg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hreg
              rw [← Result.ok_injective hreg]
          | Mem _ _ =>
            rw [hloc] at hs3; simp only at hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            rw [← Result.ok_injective hs3]
          | Flags =>
            rw [hloc] at hs3; simp only at hs3
            obtain ⟨_, -, hs3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs3
            rw [← Result.ok_injective hs3]
        exact hts.trans ht
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨s, j⟩ y' ht step
    unfold certcheck_mach.apply_writes_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step
        exact ht
    · cases Result.ok_injective step
      exact ht

private theorem apply_writes_terms (R : Reads) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ws : Slice opt_verify.seg.Write} {b : Bool}
    (h : certcheck_mach.apply_writes ar st ws = ok (b, ar', st')) : st'.terms = st.terms := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have ht1 : st1.terms = st.terms := (BeamcProofs.CertCheck.ApplyWrites.loop0_sstep R h0).1.2.2.2.2.2.2.2.1
  obtain ⟨st2, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  rw [← e.2.2]
  exact (apply_writes_loop1_terms h1).trans ht1

private theorem iter_gc_apply (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {k : Std.U32}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Gc k, false))) :
    (∃ roots kept room en, certcheck_mach.apply_gc ar st roots kept room en = ok (true, ar', st')) ∨
    (∃ (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 st3 : certcheck_mach.MState),
      ar' = ar2 ∧ st2.terms = st.terms ∧
      certcheck_mach.name_known ar2 { st2 with flags := ssa_sym.sym.NONE } = ok st3 ∧
      st'.terms = st3.terms) := by
  have bad : ∀ {α} {P : Prop} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {b : certcheck_mach.MState}
      {c : certcheck_mach.Cursor} {e : certcheck_mach.Ev} {r : Bool},
      (ok (ControlFlow.cont (a, b, c, e, r)) : Result (ControlFlow (BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.Cursor × certcheck_mach.Ev × Bool) α)) =
        ok (ControlFlow.cont (ar', st', cur', .Gc k, false)) →
      (∀ (he : e = .Gc k) (hr : r = false), False) → P := by
    intro α P a b c e r heq hf
    have e := Result.ok_injective heq
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact False.elim (hf e.2.2.2.1 e.2.2.2.2)
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · exact bad h (by rintro ⟨⟩)
  split at h
  · exact bad h (by rintro ⟨⟩)
  obtain ⟨stp, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  case h_1 hk =>
    split at h
    · split at h
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · exact bad h (by rintro ⟨⟩)
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        exact bad h (by rintro ⟨⟩)
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h
        · exact bad h (by rintro ⟨⟩)
        · exact bad h (by rintro ⟨⟩)
    · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h
      · exact bad h (by intro _ hr; cases hr)
      · exact bad h (by rintro ⟨⟩)
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact bad h (by intro _ hr; cases hr)
    · exact bad h (by rintro ⟨⟩)
  case h_3 op imm args hk =>
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, hra, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · exact bad h (by rintro ⟨⟩)
      obtain ⟨⟨b1, ar2, st2⟩, haw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain ⟨carry, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st3, hnk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨st4, hne, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        have ht1 := (BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hra).1.2.2.2.2.2.2.2.1
        have ht2 := (apply_writes_terms R haw).trans ht1
        have ht4 : st4.terms = st3.terms := by
          unfold certcheck_mach.new_epoch at hne
          peel_bind hne
          peel_bind hne
          ok_inj hne
          rw [← hne]
        exact .inr ⟨ar2, st2, st3, rfl, ht2, hnk, ht4⟩
      · exact bad h (by rintro ⟨⟩)
    obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact bad h (by rintro ⟨⟩)
  case h_4 kk ro ke rm hk =>
    obtain ⟨⟨b, ar1, st1⟩, happ, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · rename_i hb
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      rw [hb] at happ
      exact .inl ⟨_, _, _, _, happ⟩
    · exact bad h (by rintro ⟨⟩)
  case h_5 cond th el hk =>
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨⟨ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;> exact bad h (by rintro ⟨⟩)
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · exact bad h (by intro _ hr; cases hr)
    · exact bad h (by rintro ⟨⟩)
  case h_7 hk =>
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · exact bad h (by rintro ⟨⟩)
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · exact bad h (by rintro ⟨⟩)
    exact bad h (by rintro ⟨⟩)

private theorem terms_val_of_iter_gc (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (har_eq : ar2 = ar) (hst_eq : st2 = st)
    (hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (y.1, y.2.1))
    (hno2 : ar2.overflow = false)
    {w : Std.U32} {v : Std.U32} (hw : w ∈ st2.terms.val)
    (hval : ar2.nodes.val[w.val]? = some (.Val v)) :
    w ∈ y.2.1.terms.val := by
  rw [har_eq] at hno2 hval; rw [hst_eq] at hw
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, ry⟩ := y
  simp only at hr hMvY bm ⊢
  subst hr
  rcases iter_gc_apply R s choices hi with ⟨roots, kept, room, en, happ⟩ | ⟨ar2', st2', st3', rfl, ht2, hnk, ht4⟩
  · exact terms_val_of_applyGc R happ hMvY bm hno2 hw hval
  · rw [ht4] at hw
    have hw2 := name_known_terms_val hnk hw hval
    dsimp only at hw2
    rwa [ht2] at hw2

private theorem finishBarrierLoop2_grow {ws : alloc.vec.Vec opt_verify.seg.Write}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {ok1 : Bool} {j : Std.Usize}
    (h : certcheck_mach.finish_barrier_loop2 ar st ws ok1 j = ok (ar', st')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => ar.nodes.val <+: x.1.nodes.val ∧ (ar.overflow = true → x.1.overflow = true))
    (fun y => ar.nodes.val <+: y.1.nodes.val ∧ (ar.overflow = true → y.1.overflow = true))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id⟩ h
  · rintro ⟨a, s, k⟩ x' hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · split at step
      · peel_bind step as w; peel_bind step as ⟨a1, v⟩ with hv
        peel_bind step as s1; peel_bind step as j1
        ok_inj step; subst step
        have hg : a.nodes.val <+: a1.nodes.val ∧ (a.overflow = true → a1.overflow = true) := by
          split at hv
          · peel_bind hv as ⟨v1, ar5⟩ with hfr
            have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            rw [← e.1]
            exact ⟨(BeamcProofs.CertCheck.Rebuild.fresh_grow hfr).1,
              (BeamcProofs.CertCheck.Rebuild.fresh_grow hfr).2.1⟩
          · have e := Result.ok_injective hv
            simp only [Prod.mk.injEq] at e
            rw [← e.1]
            exact ⟨List.prefix_refl _, id⟩
        exact ⟨hp.1.trans hg.1, fun ho => hg.2 (hp.2 ho)⟩
      · have e := Result.ok_injective step; cases e
    · have e := Result.ok_injective step; cases e
  · rintro ⟨a, s, k⟩ y hp step
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · split at step
      · peel_bind step; peel_bind step; peel_bind step; peel_bind step
        have e := Result.ok_injective step; cases e
      · ok_inj step; subst step; exact hp
    · ok_inj step; subst step; exact hp

private theorem nodeFacts_of_barrierGcStep_some (R : Reads) {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 : certcheck_mach.MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice opt_verify.seg.Write} {c}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (hbg : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st vn)
    (hno1 : ar1.overflow = false) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar1 st1 vn := by
  unfold certcheck_mach.barrier_gc_step at hbg
  cases kind with
  | Barrier op imm args roots =>
    try dsimp only at hbg
    obtain ⟨b, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
    split at hbg
    · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      swap
      · have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e; cases e.1
      obtain ⟨sv, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      rcases BeamcProofs.CertCheck.ApplyGcSpec.gc_boundary_spec
          (lits := ⟨alloc.vec.Vec.new _⟩) R hbg with
        ⟨ho, -, -⟩ | ⟨carry, okb, arA, stA, ho, bout⟩
      · cases ho
      · cases okb with
        | true =>
          obtain ⟨v, T, G, Z, Mv, Pa, C, hst2, ⟨-, recd⟩, ch, hep1, -, hcar, fg, -, hreg,
            hG, -, hZ, -⟩ := bout
          exact nodeFacts_of_boundary_fields R (st2 := st1) (by rw [hst2]) (by rw [hst2])
            ⟨recd.1, recd.2.choose, recd.2.choose_spec.1, fun m hm =>
              (recd.2.choose_spec.2 m hm).imp id And.right⟩
            ch hep1 (hcar rfl) fg hreg hG hZ hMv bm nf hno1
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at ho; cases ho
    · obtain ⟨b1, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
      split at hbg
      · obtain ⟨_, -, hbg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbg
        have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e; exact nf
      · have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e; cases e.1
  | _ =>
    try dsimp only at hbg
    have e := Result.ok_injective hbg; simp only [Prod.mk.injEq] at e; cases e.1

private theorem nodeFacts_of_barParts (R : Reads) {ar arB : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st stB : certcheck_mach.MState}
    {ps : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {step : Std.U32}
    {vals res terms : alloc.vec.Vec Std.U32} {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (bp : BeamcProofs.CertCheck.EventBarrier.BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (bm : BeamcProofs.CertCheck.SegStep.BelowM (ar, st))
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st vn)
    (hnoB : arB.overflow = false) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts arB stB vn := by
  obtain ⟨-, l1, -, hf, -⟩ := bp
  obtain ⟨st1, hf, cs, rfl⟩ := hf
  have pre1 : ar.nodes.val <+: ar1.nodes.val := l1.1
  have bm1 : BeamcProofs.CertCheck.SegStep.BelowM (ar1, st) := fun e he =>
    ⟨lt_of_lt_of_le (bm e he).1 pre1.length_le, lt_of_lt_of_le (bm e he).2 pre1.length_le⟩
  have nf1 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar1 st vn :=
    nf.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq ⟨rfl, rfl⟩) pre1
  unfold certcheck_mach.finish_barrier at hf
  peel_bind hf as j; peel_bind hf as stp; peel_bind hf as bw
  change (ite _ _ _) = _ at hf; rw [ite_eq_iff] at hf
  rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
  · peel_bind hf as ⟨ws, k, ok1⟩
    change (ite _ _ _) = _ at hf; rw [ite_eq_iff] at hf
    rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
    · rw [ite_eq_iff] at hf
      rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
      · peel_bind hf as ⟨o, arA, stA⟩ with hg
        rcases o with _ | c
        · have e := Result.ok_injective hf; simp only [Prod.mk.injEq] at e; cases e.1
        · change (Std.bind _ _) = _ at hf
          peel_bind hf as nc; peel_bind hf as st2a with hnk
          have hst2a : BeamcProofs.CertCheck.TagsWalk.FactsEq stA st2a := by
            split at hnk
            · obtain ⟨T', -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hnk
              exact .refl _
            · cases Result.ok_injective hnk; exact .refl _
          peel_bind hf as stB' with hne; peel_bind hf as cm; peel_bind hf as vv
          peel_bind hf as ⟨arB', stC⟩ with hl2; peel_bind hf as v1'
          ok_inj hf; obtain ⟨-, rfl, rfl, -⟩ := hf
          have hgr := finishBarrierLoop2_grow hl2
          have hnoA : arA.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hgr hnoB
          have nfA := nodeFacts_of_barrierGcStep_some R hg hMv bm1 nf1 hnoA
          have e1 := BeamcProofs.CertCheck.TagsWalk.newEpoch_facts hne
          have e2 := BeamcProofs.CertCheck.TagsWalk.finishBarrierLoop2_facts hl2
          have eq := hst2a.trans (e1.trans e2)
          exact nfA.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq eq.1) hgr.1
      · ok_inj hf; obtain ⟨-, rfl, rfl, -⟩ := hf; exact nf1.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq ⟨rfl, rfl⟩) (List.prefix_refl _)
    · ok_inj hf; obtain ⟨-, rfl, rfl, -⟩ := hf; exact nf1.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq ⟨rfl, rfl⟩) (List.prefix_refl _)
  · ok_inj hf; obtain ⟨-, rfl, rfl, -⟩ := hf; exact nf1.keep (BeamcProofs.CertCheck.FactDefs.FactsKept.of_eq ⟨rfl, rfl⟩) (List.prefix_refl _)

set_option maxHeartbeats 800000 in
/-- **`StepSrc.event` at a `Gc` event**: the source stays, the epoch closes on both sides. -/
theorem invBody_event_gc (gcG : GcGrows) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {k}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa : Facts y.1) (fa2 : Facts ar2) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (tgt : GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (mc : MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (pf : PendFree ps' ps'.lits (ar2, st2)) (al : AliveIn ar2 ps' st2.epoch)
    (hctx : σt'.proc.ctxAddr = σt.proc.ctxAddr) (sm : SlotMem (cm pi ar0 w0) st2 σt')
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr' pin c cm ma pw W σs σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  obtain ⟨Zn, vn, npin, hco, hzi, ⟨hpx, vnl, -, nf, mvi, hcp⟩, hpp, ⟨-, hal⟩, hsrc, -⟩ := hb
  obtain ⟨hsrc, tvr⟩ : SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) ∧ NonLeftTvr X pi psT.src_projs.val y.1 y.2.1 vn σs :=
    match hsrc with
    | .inl h => h
    | .inr ho => (not_srcOff_of_stop (Reads.ofState σt.m) hA ht hpc hsg hi (.inr (.inl ⟨_, rfl⟩)) ho).elim
  obtain ⟨Zn', npin0, hco0, hzi', keep0, left0, carry0⟩ := tgt Zn vn npin (valOf_of hsrc hpp vnl nf) hco hzi
  -- the nodes the new state's registers and 8-byte `SpTerm` memory slots hold are pinned
  let R' := Reads.ofState (seen X W ci σt'
    (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m
  obtain ⟨npin0', hnp0⟩ : ∃ f, f = holdPin npin0 st2 R' := ⟨_, rfl⟩
  obtain ⟨npinS, hnpS⟩ : ∃ f, f = pinSlots ar2 st2 R' pin.sp npin0' := ⟨_, rfl⟩
  have more0 : ∀ x w, npin0 x = some w → npin0' x = some w := fun x w h => by rw [hnp0]; exact holdPin_of h
  have moreS : ∀ x w, npin0 x = some w → npinS x = some w := fun x w h => by rw [hnpS]; exact pinSlots_of (more0 x w h)
  have hco0' := BeamcProofs.CertCheck.Walk.CohAtP.imp
    (Q := CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin0'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fun _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins more0, h.2.known.2⟩ }⟩)
    (BeamcProofs.CertCheck.Walk.CohAtP.repin (pin' := npin0') hco0 fun x w h => by
      rw [hnp0] at h; exact holdPin_forced hco0.1 x w h)
  have hcoS := BeamcProofs.CertCheck.Walk.CohAtP.imp
    (Q := CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npinS
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fun _ (h : CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npin0'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' _) =>
        ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins (fun x w hw => by rw [hnpS]; exact pinSlots_of hw), h.2.known.2⟩ }⟩)
    (hnpS ▸ cohAtP_pinSlots fa2.1 hco0' (fun _ h => h.1.1.2.1))
  obtain ⟨npin', moreC, hcp', hco'⟩ := cohAtP_pinCur hcoS al
    (P' := fun np => CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' np
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fun _ hm _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins hm, h.2.known.2⟩ }⟩)
  have more : ∀ x w, npin0 x = some w → npin' x = some w := fun x w h => moreC x w (moreS x w h)
  have pre : y.1.nodes.val <+: ar2.nodes.val :=
    rtg_grow (Reads.ofState (seen X W ci σt y).m) gcG
      (b := ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps'))
      ((Relation.ReflTransGen.single (.iter (ps := psT) hi)).tail (.event hte)) (.inl rfl)
  have hbars' : ps'.bars = psT.bars := by
    cases tgt_event_rec (Reads.ofState (seen X W ci σt y).m) hte with
    | same ng _ _ _ => exact absurd rfl (ng _)
    | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
    | gc _ _ _ _ _ _ _ _ h _ _ => exact h
  have hbars : ∀ b ∈ psT.bars.val, b ∈ ps'.bars.val := fun b hb => by rw [hbars']; exact hb
  have hres := BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte
  have keep : ∀ x, Pend ps' x → (∀ j, y.1.nodes.val[x]? ≠ some (.Fresh j)) → npin' x = npin x :=
    fun x hx hnf => by
      obtain ⟨_, w, -, -, hw⟩ := (hpp x (BeamcProofs.CertCheck.PendPin.Pend.of_push hres hbars hx)).resolve_left
        fun ⟨j, hj⟩ => hnf j hj
      rw [hw]
      exact more x w ((keep0 x hx hnf).trans hw)
  have mvi' := mc Zn vn npin vn Zn' npin' (valOf_of hsrc hpp vnl nf) hco hzi mvi hco'
    (fun r x h => by
      obtain ⟨b, hb⟩ := holdPin_held (npin := npin0) (R := R') h
      exact ⟨b, moreC _ _ (by rw [hnpS]; exact pinSlots_of (by rw [hnp0]; exact hb))⟩)
    (fun e he hfac h8 hsp => let ⟨b, hb⟩ := pinSlots_mem_held (npin := npin0') (R := R') (sp := pin.sp) he hfac h8 hsp
      ⟨b, moreC _ _ (by rwa [hnpS])⟩) hcp
    fun hng m m' hm hm' => by
      rcases hng with hnot | hnc
      · exact ⟨fun x w hx => more x w ((carry0 hnot m m' hm hm').1 x w hx), (carry0 hnot m m' hm hm').2⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hasp, hwr⟩ := ht
        obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := apply_src_projs_fields hasp
        have hblt := walkRun_bars_lt (Reads.ofState σt.m) (fun _ hb => by rw [hps0] at hb; cases hb) hwr
          (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
        have hbars_eq : ps'.bars = psT.bars := by
          have hr := BeamcProofs.CertCheck.WalkRecord.tgt_event_rec (Reads.ofState σt.m) hte
          cases hr with
          | same _ _ _ hp1 => rw [hp1]
          | lit _ _ _ _ _ _ _ _ _ hbars _ => exact hbars
          | gc _ _ _ _ _ _ _ _ hbars _ _ => exact hbars
        obtain ⟨hpos, b, hb, hbe, _⟩ := hnc
        rw [hbars_eq] at hb
        have h1 := hblt b hb
        have h2 := tgt_gc_epoch (Reads.ofState σt.m) (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hi hte
        dsimp only at hbe hpos
        omega
  have hnf2 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 vn := by
    have ⟨har_eq, hst_eq, _⟩ : ar2 = ar ∧ st2 = st ∧ ∀ p ∈ ps'.lits.v.val, p ∈ psT.lits.v.val := by
      obtain ⟨ep, -, -, h1, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
      obtain ⟨-, -, ha, hs, -⟩ := BeamcProofs.CertCheck.AliveCollect.gc_table hte h1
      refine ⟨ha, hs, ?_⟩
      cases tgt_event_rec (Reads.ofState σt.m) hte with
      | same ng _ _ _ => exact absurd rfl (ng _)
      | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
      | gc _ _ _ _ _ _ _ _ _ sub _ => exact sub
    have hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val :=
      (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo (Reads.ofState σt.m) ht
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi)).1
    exact nodeFacts_of_iter_gc (Reads.ofState σt.m) hi har_eq hst_eq hMvY hco.2.1 nf pre fa2.2.2.1
  exact ⟨Zn', vn, npin', hco', hzi', ⟨hpx.trans hctx.symm, vnl, sm, hnf2, mvi', hcp'⟩,
    hpp.of_push pre hres hbars keep, ⟨pf, al⟩,
    .inl ⟨srcPart_gc (Reads.ofState (seen X W ci σt y).m) gcG hA ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hpc hsg hi hte
      hsrc lk lf hco fa hal termL (fun r v hf ha hl => by
        obtain ⟨w, hw, hl'⟩ := left0 r v hf ha hl
        exact ⟨w, more _ _ hw, hl'⟩),
      fun hnl hpc' hnd w v x hw hval hvx hnr hq => by
        have hsp_eq : ps'.src_projs = psT.src_projs := by
          have h := hte
          unfold certcheck_mach.path_check.tgt_event at h
          try simp only at h
          peel_bind h as ep; peel_bind h as L; peel_bind h as v1; peel_bind h as l
          peel_bind h as b; peel_bind h as v; peel_bind h as prev; peel_bind h as now; peel_bind h as v3
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq, true_and] at e
          obtain ⟨-, -, rfl, -⟩ := e; rfl
        have ⟨har_eq, hst_eq, _⟩ : ar2 = ar ∧ st2 = st ∧ ∀ p ∈ ps'.lits.v.val, p ∈ psT.lits.v.val := by
          obtain ⟨ep, -, -, h1, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
          obtain ⟨-, -, ha, hs, -⟩ := BeamcProofs.CertCheck.AliveCollect.gc_table hte h1
          refine ⟨ha, hs, ?_⟩
          cases tgt_event_rec (Reads.ofState σt.m) hte with
          | same ng _ _ _ => exact absurd rfl (ng _)
          | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
          | gc _ _ _ _ _ _ _ _ _ sub _ => exact sub
        have hMvY : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val :=
          (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo (Reads.ofState σt.m) ht
            (BeamcProofs.RouteB.Checker.Walk.iter_running hi)).1
        have hw0 : w ∈ y.2.1.terms.val :=
          terms_val_of_iter_gc (Reads.ofState σt.m) hi har_eq hst_eq hMvY hco.2.1 fa2.2.2.1 hw hval
        have hlt : w.val < y.1.nodes.val.length :=
          hco.2.2.1.2.1 w (by simpa [BeamcProofs.Ssa.deref_val] using hw0)
        have hval0 : y.1.nodes.val[w.val]? = some (.Val v) := by
          cases hg : y.1.nodes.val[w.val]? with
          | none => rw [List.getElem?_eq_none_iff] at hg; omega
          | some n0 =>
            have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hg
            rw [hval] at this; cases this; rfl
        exact tvr hnl hpc' hnd w v x hw0 hval0 hvx hnr (hsp_eq ▸ hq)⟩, tpc⟩

/-- A `Gc` event leaves the arena and the state as the step left them, and only drops literals. -/
theorem gc_event_same {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k} (R : Reads)
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ar2 = ar ∧ st2 = st ∧ ∀ p ∈ ps'.lits.v.val, p ∈ ps.lits.v.val := by
  obtain ⟨ep, -, -, h1, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive h
  obtain ⟨-, -, ha, hs, -⟩ := BeamcProofs.CertCheck.AliveCollect.gc_table h h1
  refine ⟨ha, hs, ?_⟩
  cases tgt_event_rec R h with
  | same ng _ _ _ => exact absurd rfl (ng _)
  | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
  | gc _ _ _ _ _ _ _ _ _ sub _ => exact sub

theorem gc_src_proj_words {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    ps'.src_proj_words = ps.src_proj_words := by
  unfold certcheck_mach.path_check.tgt_event at h
  try simp only at h
  peel_bind h as ep; peel_bind h as L; peel_bind h as v1; peel_bind h as l
  peel_bind h as b; peel_bind h as v; peel_bind h as prev; peel_bind h as now; peel_bind h as v3
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨-, -, rfl, -⟩ := e
  rfl

/-- **The pending results at a collection step**: out of the collection's states (`PendOK`), and still out of
the walk's state after it. `hom`: the CSR homes' invariant along the walk (HomesInv). -/
theorem pend_gc_step (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {sp rm : Std.U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    (fa : Facts ar) (ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    {arH : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hom : BeamcProofs.CertCheck.HomesSp.HomesInv arH (y.1, y.2.1))
    (pf : PendFree psT psT.lits (y.1, y.2.1))
    (hcs : ∀ b ∈ y.2.1.ctx_slots.val, (∃ k, y.1.nodes.val[b.val]? = some (.Val k)) → ¬ Pend psT b.val)
    (pendVal : ∀ x, Pend psT x → (∃ v, y.1.nodes.val[x]? = some (.Val v)) ∨
      ∃ j, y.1.nodes.val[x]? = some (.Fresh j))
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val) :
    (∀ saved ar1 st1 ar3 st3, BeamcProofs.CertCheck.ApplyGcSpec.GcOut R ps'.lits
      y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1
      ar3 st3 ar st → BeamcProofs.CertCheck.WalkGcStep.PendOK (Pend ps') ps'.lits ar1 st1 st3) ∧
    PendFree ps' ps'.lits (ar2, st2) := by
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same R hte
  have hbars : ps'.bars = psT.bars := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
    exact h
  have down : ∀ x, Pend ps' x → Pend psT x := fun x hx =>
    BeamcProofs.CertCheck.PendPin.Pend.of_push (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte)
      (fun b hb => by rw [hbars]; exact hb) hx
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  have happ := BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp hi hstp
    (fun _ _ e => by cases e) hk
  have hspw := gc_src_proj_words hte
  have pf' : PendFree psT ps'.lits (ay, sy) := ⟨pf.1, fun p hp => pf.2.1 p (sub p hp), pf.2.2⟩
  have hcs_of : ∀ {saved ar1 st1 ar3 st3 aF sF},
      BeamcProofs.CertCheck.ApplyGcSpec.GcOut R ps'.lits ay sy (alloc.vec.Vec.deref ro)
        (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1 ar3 st3 aF sF →
      ∀ b ∈ st3.ctx_slots.val, (∃ k, ay.nodes.val[b.val]? = some (.Val k)) → ¬ Pend psT b.val := by
    intro saved ar1 st1 ar3 st3 aF sF out b hb hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, rfl, -, ch, -, -, -, -, -, -, -, -, -, hC, -⟩ := out
    exact hcs b (by
      have h1 : st1.ctx_slots = sy.ctx_slots := ch.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [← h1]; exact (hC b hb).1) hbv
  have hMv1 : ∀ {saved ar1 st1 ar3 st3 arO stO}, BeamcProofs.CertCheck.ApplyGcSpec.GcOut R ps'.lits
      ay sy (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1
      ar3 st3 arO stO → ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val := fun out => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, ch, -⟩ := out
    have hm := (BeamcProofs.CertCheck.TagsWalk.step_facts ch.1).2.1
    have he := ch.1.2.2.2.2.1
    rw [hm, he]; exact hMv
  refine ⟨fun saved ar1 st1 ar3 st3 out x hx =>
    (BeamcProofs.CertCheck.PendCollect.pend_gcOut out fa ba hom pf' (hcs_of out) pendVal (hMv1 out)).1 x (down x hx), ?_⟩
  obtain ⟨_, _, _, _, _, out⟩ := BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := ps'.lits) R happ
  have h := (BeamcProofs.CertCheck.PendCollect.pend_gcOut out fa ba hom pf' (hcs_of out) pendVal (hMv1 out)).2
  exact ⟨h.1.monoL fun i hn hp => hn (down i hp),
    fun p hp => (h.2.1 p hp).monoL fun i hn hp => hn (down i hp),
    fun q hq => (h.2.2 q (by rw [← hspw]; exact hq)).monoL fun i hn hp => hn (down i hp)⟩

/-- **The pending results stay out of the state at `B_BIFCMP`.** -/
theorem pend_bifcmp_step (R : Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {imm args} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1))
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (pf : PendFree psT psT.lits (y.1, y.2.1)) : PendFree ps' ps'.lits (ar2, st2) := by
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same R hte
  have hbars : ps'.bars = psT.bars := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive hte
    exact h
  have down : ∀ x, Pend ps' x → Pend psT x := fun x hx =>
    BeamcProofs.CertCheck.PendPin.Pend.of_push (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte)
      (fun b hb => by rw [hbars]; exact hb) hx
  have gr := walkRun_grow R gcG (barGrows gcG) ((WalkRun.refl (ps0 := psT)).iter hi)
    (.inr fun _ h => by cases h)
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  have cv := BeamcProofs.CertCheck.PendCollect.cov_bifcmp R s choices stp hi hstp hk
    (fun _ e => by cases e) (fun _ => ba) swf pf.1
  have hspw := gc_src_proj_words hte
  exact ⟨cv.monoL fun i hn hp => hn (down i hp),
    fun p hp => ((pf.2.1 p (sub p hp)).mono gr).monoL fun i hn hp => hn (down i hp),
    fun q hq => ((pf.2.2 q (by rw [← hspw]; exact hq)).mono gr).monoL fun i hn hp => hn (down i hp)⟩

open Classical in
/-- The pins after a collection: the pending results keep theirs. -/
noncomputable def gcPin (ps' : certcheck_mach.path_check.P) (npin : Nat → Option (BitVec 64)) (x : Nat) :
    Option (BitVec 64) :=
  if Pend ps' x then npin x else none

open Classical in
/-- The pins after a collection: the pending results keep theirs, and any other node held by a register of `st'`
is pinned to that register's word (so moved `Fresh` nodes kept in registers remain pinned across the epoch). -/
noncomputable def gcPinH (ps' : certcheck_mach.path_check.P) (npin : Nat → Option (BitVec 64))
    (st' : certcheck_mach.MState) (R' : Reads)
    (mv : Nat → Option (BitVec 64) := fun _ => none) (x : Nat) : Option (BitVec 64) :=
  if Pend ps' x then npin x
  else if h : ∃ r, RegHolds st' r x then some (R'.reg (Classical.choose h)) else mv x

/-- A `Gc` step's event names the step. -/
theorem iter_gc_step (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {cur cur' : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {k : Std.U32} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Gc k, run'))) (hstp : s.steps.val[cur.step.val]? = some stp)
    {sp ro ke rm} (hk : stp.kind = .Gc sp ro ke rm) : k = cur.step := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h
    simp at e
  split at h
  · have e := Result.ok_injective h
    simp at e
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  dsimp only at h
  obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur',
    certcheck_mach.Ev.Gc k, run')) at h
  split at h
  · have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Gc.injEq] at e
    exact e.2.2.2.1.symm
  · have e := Result.ok_injective h
    simp at e

private theorem iter_barrier_kind (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {cur cur' : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {step op : Std.U32} {imm : alloc.vec.Vec Std.U64} {args : alloc.vec.Vec Std.U32}
    {run' : Bool} (ss : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Barrier step op imm args, run')))
    (hstp : s.steps.val[step.val]? = some ss) (hrun' : run' = false) :
    ∃ imm' args' roots', ss.kind = .Barrier op imm' args' roots' := by
  subst hrun'
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h; simp at e
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨stp', hidx', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt', hstp_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx'
  cases hstpk : stp'.kind with
  | Barrier op0 imm0 args0 roots0 =>
    rw [hstpk] at h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1
      · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b2
        · obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Barrier.injEq] at e
          have hstep_eq : cur.step = step := e.2.2.2.1.1
          have hop_eq : op0 = op := e.2.2.2.1.2.1
          have hcv : (UScalar.cast .Usize cur.step).val = step.val := by
            rw [hstep_eq]
            exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
          have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some ss := by
            rw [hcv]; exact hstp
          have est : stp' = ss := by
            rw [List.getElem?_eq_getElem hlt'] at e2
            have he2 : s.steps.val[(UScalar.cast .Usize cur.step).val] = ss := Option.some.inj e2
            exact hstp_eq.trans he2
          rw [← est, hstpk, hop_eq]
          exact ⟨imm0, args0, roots0, rfl⟩
        · have e := Result.ok_injective h; simp at e
      · have e := Result.ok_injective h; simp at e
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1
      · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have e := Result.ok_injective h; simp at e
        · simp only [↓reduceIte] at h
          obtain ⟨⟨b3, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases b3
          · have e := Result.ok_injective h; simp at e
          · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h; simp at e
      · have e := Result.ok_injective h; simp at e
  | Float =>
    rw [hstpk] at h
    by_cases hf : (stp'.fails != ssa_sym.sym.NONE) = true
    · rw [if_pos hf] at h
      by_cases hch : UScalar.cast .Usize cur.choice ≥ choices.len
      · rw [if_pos hch] at h; have e := Result.ok_injective h; simp at e
      · rw [if_neg hch] at h
        obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        by_cases hgt : i6 > 1#u32
        · rw [if_pos hgt] at h; have e := Result.ok_injective h; simp at e
        · rw [if_neg hgt] at h
          obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i9, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨⟨p, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if p = ssa_sym.sym.NONE then _ else _) = _ at h
          by_cases hp : p = ssa_sym.sym.NONE
          · rw [if_pos hp] at h; have e := Result.ok_injective h; simp at e
          · rw [if_neg hp] at h
            by_cases h8 : i8 = 1#u32
            · rw [if_pos h8] at h; simp at h
            · rw [if_neg h8] at h
              obtain ⟨⟨b, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              cases b <;> (simp at h)
    · rw [if_neg hf] at h
      obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b <;> (simp at h)
  | Stutter =>
    rw [hstpk] at h
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b <;> (simp at h)
  | Gc _ _ _ _ =>
    rw [hstpk] at h
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b <;> (simp at h)
  | Branch _ _ _ =>
    rw [hstpk] at h
    dsimp only at h
    by_cases hch : UScalar.cast .Usize cur.choice ≥ choices.len
    · rw [if_pos hch] at h; have e := Result.ok_injective h; simp at e
    · rw [if_neg hch] at h
      obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      by_cases hgt : i6 > 1#u32
      · rw [if_pos hgt] at h; have e := Result.ok_injective h; simp at e
      · rw [if_neg hgt] at h
        obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i9, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨c, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if c = ssa_sym.sym.NONE then _ else _) = _ at h
        by_cases hc : c = ssa_sym.sym.NONE
        · rw [if_pos hc] at h; have e := Result.ok_injective h; simp at e
        · rw [if_neg hc] at h
          obtain ⟨⟨ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if i8 = 0#u32 then _ else _) = _ at h
          by_cases h8 : i8 = 0#u32
          · rw [if_pos h8] at h; have e := Result.ok_injective h; simp at e
          · rw [if_neg h8] at h; have e := Result.ok_injective h; simp at e
  | Join =>
    rw [hstpk] at h
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b <;> (simp at h)
  | End =>
    rw [hstpk] at h
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases o with
    | none => have e := Result.ok_injective h; simp at e
    | some e0 =>
      obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o1 with
      | none => have e := Result.ok_injective h; simp at e
      | some r =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases b <;> (simp at h)

/-- **`GcTgt` at a collection step**: P1 / P3's `cohAtP_applyGc_keepPend` from the walk's environment in the
old epoch to the one in the new (`GcPremPin`'s `P'`, whose live set is `aliveVal_gc`'s). -/
theorem gcTgt_step {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}
    {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin} {W : SegCalls} {ci : Std.Usize}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {stp : opt_verify.seg.SymStep} {sp rm : Std.U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .Gc sp ro ke rm)
    (fa : Facts ar) (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (sia : BeamcProofs.CertCheck.Walk.InArena (ar, st))
    (prem : ∀ Zn vn npin, Vo vn npin →
      BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn → ∃ Zn' mv,
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn' ∧
      (∀ x w, mv x = some w → (∃ e ∈ st2.mem.val, e.2.2.val = x) ∧
        ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn'
          (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          ar2 st2 E ρ φ → E.spEntry = pin.sp → ρ x = w) ∧
      BeamcProofs.CertCheck.WalkGcStep.GcPremPin Zn Zn' (Reads.ofState (seen X W ci σt y).m) (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ma npin vn ps'.lits y.1 y.2.1
        (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) ar st
        (CutEnvV X entryCsr pin ma Zn npin y psT)
        (CutEnvV X entryCsr' pin ma Zn'
          (gcPinH ps' npin st2
            (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps'))
    (pok : ∀ saved ar1 st1 ar3 st3, BeamcProofs.CertCheck.ApplyGcSpec.GcOut (Reads.ofState (seen X W ci σt y).m) ps'.lits
      y.1 y.2.1 (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (sp != ssa_sym.sym.NONE) saved ar1 st1
      ar3 st3 ar st → BeamcProofs.CertCheck.WalkGcStep.PendOK (Pend ps') ps'.lits ar1 st1 st3)
    (hMv : ∀ m ∈ y.2.1.moved.val, m.1.val ≤ y.2.1.epoch.val) :
    GcTgt Vo X entryCsr entryCsr' pin W ci cm ma σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  classical
  intro Zn vn npin vo hco hzi
  obtain ⟨Zn', mv, hzi', hmvF, pr⟩ := prem Zn vn npin vo hco hzi
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same (Reads.ofState (seen X W ci σt y).m) hte
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  have happ := BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp hi hstp
    (fun _ _ e => by cases e) hk
  obtain rfl := iter_gc_step s choices stp hi hstp hk
  refine ⟨Zn', gcPinH ps' npin st2
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv,
    ?_, hzi', fun x hx _ => by simp [gcPinH, hx], fun r v hf ⟨e, alv, he, ha, hr⟩ _ =>
    (BeamcProofs.CertCheck.AliveCollect.gc_fresh_dead hte hstp hk hf he ha hr).elim, fun hng => ?_⟩
  · obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci', ecm, ema, evn, pn, hp⟩ :=
      BeamcProofs.CertCheck.WalkGcStep.cohAtP_applyGc_keepPend
        (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _)
        (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) _ _ happ (hco.lits_sub sub) fa nnv sia (Pend ps') pr
        pok (BeamcProofs.CertCheck.Walk.pendStable_walkEnvS fun _ h => h.2.2) hMv
    refine ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci', ecm, ema, evn, fun x w hx => ?_, hp⟩
    by_cases hp' : Pend ps' x
    · exact pn x w (by simp [gcPinH, hp'] at hx; simp [hp', hx])
    · by_cases hr : ∃ r, RegHolds st2 r x
      · simp [gcPinH, hp', hr] at hx
        subst hx
        have hs := Classical.choose_spec hr
        exact ⟨sia.1.2.1 _ _ hs, (hc.hm.regs _ _ hs).symm⟩
      · simp [gcPinH, hp', hr] at hx
        obtain ⟨⟨e, he, rfl⟩, hf⟩ := hmvF x w hx
        exact ⟨(sia.2.1 e he).2, hf E ρ φ hc hp.1.1.2.1⟩
  · have hnb : certcheck_mach.path_check.bifcmp_step s cy.step = ok false := by
      unfold certcheck_mach.path_check.bifcmp_step
      have hlen : cy.step.val < s.steps.val.length := (List.getElem?_eq_some_iff.mp hstp).1
      have hget := (List.getElem?_eq_some_iff.mp hstp).2
      have hcv : (UScalar.cast .Usize cy.step).val = cy.step.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have hlt' : (UScalar.cast .Usize cy.step).val < s.steps.val.length := by rw [hcv]; exact hlen
      simp only [lift, bind_ok]
      rw [if_neg (by simpa [alloc.vec.Vec.len] using Nat.not_le_of_lt hlt')]
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt_verify.seg.SymStep) s.steps
          (UScalar.cast .Usize cy.step) = ok stp := by
        simp only [alloc.vec.Vec.index, Slice.index_usize]
        rw [show s.steps.slice[UScalar.cast .Usize cy.step]? = some stp by
          change s.steps.val[(UScalar.cast .Usize cy.step).val]? = some stp
          rw [hcv]
          exact hstp]
      rw [hidx]
      simp [hk]
    exact (hng (by rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).2.1 cy.step rfl hnb]; simp)).elim

/-- **`GcTgt` at `B_BIFCMP`**: the epoch opens in the memory after the comparison, with the environment
unchanged (`coh`: BIFCMP-WALK, `FrameKept.cohAtP_bifcmp_row`), and the nodes alive are the old ones
(`AliveCollect.aliveVal_bifcmp`, B3). The epoch opens without room (`room`), so the walk drops its allocation zone: of
the heap limit after the runtime's comparison nothing is asked (`ZonesDrop.zonesIn_dropAlloc`). -/
theorem gcTgt_bifcmp (gcG : GcGrows) {Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop}
    {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {W : SegCalls} {ci : Std.Usize}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hb : certcheck_mach.path_check.bifcmp_step s k = ok true)
    (hep : y.2.1.epoch.val + 1 = st.epoch.val) (terms : st.terms = y.2.1.terms) (al : AliveIn y.1 psT y.2.1.epoch)
    (coh : ∀ Zn vn npin, Vo vn npin → CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st))
    (view : (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'))
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt') (memOpen : ma.Carries y.2.1.epoch.val st.epoch.val σt'.m.mem)
    (room : ¬ st.room > 0#i64)
    (hmem : ∀ m m', ma y.2.1.epoch.val = some m → ma st.epoch.val = some m' →
      (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) m).Le
        (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') m'))
    (zones : ∀ Zn, BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn)) :
    GcTgt Vo X entryCsr entryCsr pin W ci cm ma σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps' := by
  intro Zn vn npin vo hco hzi
  obtain ⟨rfl, rfl, sub⟩ := gc_event_same (Reads.ofState (seen X W ci σt y).m) hte
  have pre : y.1.nodes.val <+: ar2.nodes.val :=
    rtg_grow (Reads.ofState (seen X W ci σt y).m) gcG (b := ((ar2, st2, cur, certcheck_mach.Ev.Gc k, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  have old := BeamcProofs.CertCheck.AliveCollect.aliveVal_bifcmp hte hb hep
  refine ⟨BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn, npin, ?_, zones Zn hzi, fun _ _ _ => rfl, fun r v _ _ ⟨w, hw, hr⟩ =>
    ⟨w, hw, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono view hr⟩,
    fun _ m m' hm hm' => ⟨fun _ _ h => h, view, hmem m m' hm hm'⟩⟩
  refine ((BeamcProofs.CertCheck.ZonesDrop.cohAtP_dropAlloc room (coh Zn vn npin vo hco hzi)).viewMono view |>.setEpoch
    (P' := CutEnvV X entryCsr pin ma (BeamcProofs.CertCheck.ZonesDrop.dropAlloc Zn) npin
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') st2.epoch.val
    fun E _ _ vw em hE => ⟨hE.1, BeamcProofs.CertCheck.Walk.EpochEnv.opens em memOpen.1
      (fun a x hx => BeamcProofs.RouteB.Cut.Word.heapView_in_mem off a x (vw.1 a x hx)) hE.2.sees
      (fun u hu => hE.2.live u ((old u hu).back al pre)) ⟨hE.2.known.1.keep pre terms (fun _ => rfl)
        (BeamcProofs.CertCheck.TagsWalk.iter_factsKept_of_not_gc (y' := (ar2, st2, cur, certcheck_mach.Ev.Gc k, false)) (Reads.ofState σt.m) hi (fun _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun stp hstp sp ro ke rm hk => by
          have hi' : certcheck_mach.next_event_loop.body s choices y.1 y.2.1 y.2.2.1 y.2.2.2.1 true =
              ok (ControlFlow.cont (ar2, st2, cur, certcheck_mach.Ev.Gc k, false)) := by
            have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
            unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
            rwa [hrun] at hi
          have ek := iter_gc_step s choices stp hi' hstp hk
          subst ek
          unfold certcheck_mach.path_check.bifcmp_step at hb
          obtain ⟨ci', hci', hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          dsimp only at hb
          split at hb
          · simp at hb
          · obtain ⟨i3, hi3, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨stp', hidx, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
            have hcv : i3.val = y.2.2.1.step.val := by
              simpa [lift] using congrArg UScalar.val (Result.ok_injective hi3).symm
            have e2 : s.steps.val[i3.val]? = some stp := by rw [hcv]; exact hstp
            have est : s.steps.val[i3.val] = stp := by
              rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
            rw [est, hk] at hb
            cases Result.ok_injective hb)), hE.2.known.2.next (BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).1 hep
        ⟨memOpen.2.trans (hE.2.known.2 _ ⟨le_rfl, fun g _ => by omega⟩).1, _, memOpen.1, fun a x hx => BeamcProofs.RouteB.Cut.Word.heapView_in_mem off a x (vw.1 a x hx)⟩⟩⟩).lits_sub sub

/-- **An accepted event that restarts the walk** is a barrier, a `Gc` event or a branch. -/
theorem event_cases {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (nobad : ∀ k, ev ≠ .Bad k) (nofail : ∀ a b d, ev ≠ .Fails a b d) :
    (∃ a b d e, ev = .Barrier a b d e) ∨ (∃ k, ev = .Gc k) ∨ ∃ a b d, ev = .Branch a b d := by
  cases ev with
  | Barrier a b d e => exact .inl ⟨a, b, d, e, rfl⟩
  | Gc k => exact .inr (.inl ⟨k, rfl⟩)
  | Branch a b d => exact .inr (.inr ⟨a, b, d, rfl⟩)
  | Fails a b d => exact absurd rfl (nofail a b d)
  | Bad k => exact absurd rfl (nobad k)
  | End a e =>
    unfold certcheck_mach.path_check.tgt_event at h
    have e := Result.ok_injective h
    simp at e

/-! ## The barrier, both sides -/

open Classical in
/-- The pins after a barrier: the pending results keep theirs (`fz` pins the call's fresh results among
them), and a node a register of the new state holds takes that register's word: so a tail BIF's result, a
`Fresh` node in the return register, is pinned to the returned word (`LeftWord`). Any other node that had a pin has its
word of `fz`: none at a collecting call, whose `fz` is only on new nodes, its old pin at one that moves nothing. -/
noncomputable def barPin (ps' : certcheck_mach.path_check.P) (npin fz : Nat → Option (BitVec 64))
    (st2 : certcheck_mach.MState) (R' : Reads) (mv : Nat → Option (BitVec 64) := fun _ => none)
    (x : Nat) : Option (BitVec 64) :=
  match (if Pend ps' x then (fz x).or (npin x) else none) with
  | some w => some w
  | none =>
    if h : ∃ r, RegHolds st2 r x then some (R'.reg (Classical.choose h))
    else if (npin x).isSome then fz x else if Pend ps' x then none else mv x

/-- A pin after a barrier is a pending result's, forced by a register, or `fz`'s at a node that had one. -/
theorem barPin_cases {ps' : certcheck_mach.path_check.P} {npin fz : Nat → Option (BitVec 64)}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState} {R' : Reads}
    {mv : Nat → Option (BitVec 64)}
    {Zn' : BeamcProofs.CertCheck.Region.Zones} (sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2)) {x : Nat}
    {w : BitVec 64} (h : barPin ps' npin fz st2 R' mv x = some w) :
    (Pend ps' x ∧ (fz x).or (npin x) = some w) ∨ BeamcProofs.CertCheck.Walk.Forced Zn' R' (ar2, st2) x w ∨
      ((npin x).isSome ∧ (¬ ∃ r, RegHolds st2 r x) ∧ fz x = some w) ∨
      (¬ Pend ps' x ∧ (¬ ∃ r, RegHolds st2 r x) ∧ npin x = none ∧ mv x = some w) := by
  unfold barPin at h
  by_cases hp : Pend ps' x
  · rw [if_pos hp] at h
    cases hfo : (fz x).or (npin x) with
    | some w' =>
      rw [hfo] at h; dsimp only at h; cases h; exact .inl ⟨hp, rfl⟩
    | none =>
      rw [hfo] at h; dsimp only at h
      split at h
      · rename_i hr
        have hs := Classical.choose_spec hr
        cases h
        exact .inr (.inl ⟨sia.1.2.1 _ _ hs, fun E ρ φ hc => (hc.hm.regs _ _ hs).symm⟩)
      split at h
      · rename_i hn
        exact .inr (.inr (.inl ⟨hn, by assumption, h⟩))
      · cases h
  · rw [if_neg hp] at h
    dsimp only at h
    split at h
    · rename_i hr
      have hs := Classical.choose_spec hr
      cases h
      exact .inr (.inl ⟨sia.1.2.1 _ _ hs, fun E ρ φ hc => (hc.hm.regs _ _ hs).symm⟩)
    split at h
    · rename_i hn
      exact .inr (.inr (.inl ⟨hn, by assumption, h⟩))
    · rename_i hn
      exact .inr (.inr (.inr ⟨hp, by assumption, Option.not_isSome_iff_eq_none.mp hn, h⟩))

/-- At a collecting call (`fz` only on nodes without a pin) a node that is not pending is pinned to its register's
word or a moved-node word. -/
theorem barPin_forced {ps' : certcheck_mach.path_check.P} {npin fz : Nat → Option (BitVec 64)}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState} {R' : Reads}
    {mv : Nat → Option (BitVec 64)}
    {Zn' : BeamcProofs.CertCheck.Region.Zones} (sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2)) :
    ∀ x w, ¬ Pend ps' x → (∃ r, RegHolds st2 r x) → barPin ps' npin fz st2 R' mv x = some w →
      BeamcProofs.CertCheck.Walk.Forced Zn' R' (ar2, st2) x w := by
  intro x w hp hr h
  rcases barPin_cases sia h with ⟨h, -⟩ | h | ⟨-, hnr, -⟩ | ⟨-, hnr, -, -⟩
  · exact absurd h hp
  · exact h
  · exact absurd hr hnr
  · exact absurd hr hnr

theorem barPin_kept {ps' : certcheck_mach.path_check.P} {npin fz : Nat → Option (BitVec 64)}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState} {R' : Reads}
    {mv : Nat → Option (BitVec 64)}
    {Zn' : BeamcProofs.CertCheck.Region.Zones} (sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2))
    (old : ∀ x w, npin x = some w → fz x = some w)
    (hmv : ∀ x w, mv x = some w → npin x = none → fz x = some w) :
    ∀ x w, barPin ps' npin fz st2 R' mv x = some w →
      fz x = some w ∨ BeamcProofs.CertCheck.Walk.Forced Zn' R' (ar2, st2) x w := by
  intro x w h
  rcases barPin_cases sia h with ⟨-, h⟩ | h | ⟨-, -, h⟩ | ⟨-, -, hn, hm⟩
  · cases hf : fz x with
    | some wf => rw [hf, Option.some_or] at h; cases h; exact .inl rfl
    | none =>
      rw [hf, Option.none_or] at h
      exact absurd (hf.symm.trans (old x w h)) (by simp)
  · exact .inr h
  · exact .inl h
  · exact .inl (hmv x w hm hn)

/-- Target-side facts supplied by `BarTgt` to `LiftAsp` across `apply_src_projs` at a collecting barrier. -/
abbrev AspFacts {World : Type} (X : CutCtx World) (ma : BeamcProofs.SsaSym.W.Openings)
    (Zn' : BeamcProofs.CertCheck.Region.Zones) (σt' : BeamcProofs.Sim.MachEv.State World)
    (vn' : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (seg : opt_verify.seg.Segment)
    (st : certcheck_mach.MState) (ps : certcheck_mach.path_check.P)
    (cur : certcheck_mach.Cursor) (step : Std.U32)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState)
    (cur2 : certcheck_mach.Cursor) : Prop :=
  ∀ vals ar1 res terms arB stB psMid psAsp,
    BeamcProofs.CertCheck.EventBarrier.BarParts ar seg st ps cur step vals ar1 res terms arB stB cur2 →
    psMid.src_proj_words.val = [] →
    certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
    (∀ e ∈ stB.tags.val, ∀ a', arB.nodes.val[e.1.val]? ≠ some (.Load a' stB.epoch)) ∧
    (∀ e ∈ stB.sizes.val, ∀ a', arB.nodes.val[e.1.val]? ≠ some (.Load a' stB.epoch)) ∧
    (∀ a x, (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt').stable a = some x →
      a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8) ∧
    (∀ M a x, ma stB.epoch.val = some M →
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt').stable a = some x →
      M.read64 a = BitVec.ofNat 64 x.toNat) ∧
    (∃ M, ma stB.epoch.val = some M) ∧
    (∀ t ∈ stB.terms.val, ((wArena arB)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ ty x, vn' t.val = some (ty, x) → ty = .Term)

open Classical in
/-- **The target's half of a barrier event**: from every valuation of the walk at the barrier, the call's
collection as `CPrem` asks (`P'` the environment of the epoch it opens), or at a call that moves nothing (`B_ADD`,
`B_SUB`) the valuation after it at the old pins and the results'; the new zones the machine's. The value map is
`excVn`'s: at a call that raised, a paired result means the raw word. -/
def BarTgt (Vo : (Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) → (Nat → Option (BitVec 64)) → Prop)
    (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (W : SegCalls) (ci : Std.Usize)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (seg : opt_verify.seg.Segment)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (step : Std.U32)
    (psT ps' : certcheck_mach.path_check.P) : Prop :=
  ∀ Zn vn npin, Vo vn npin → CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st) →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ∃ Zn' fz mv,
      ((BeamcProofs.CertCheck.EventBarrier.CPrem (Zn := Zn)
          (hv := BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (Pend ps') (Reads.ofState (seen X W ci σt y).m)
          (Reads.ofState (seen X W ci σt' y').m) Zn' (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ma
          (excVn psT ps' npin vn) npin fz ps'.lits ar
          seg st psT cur step y'.1 y'.2.1 y'.2.2.1 (CutEnvV X entryCsr pin ma Zn npin y psT)
          (CutEnvV X entryCsr' pin ma Zn' (barPin ps' npin fz y'.2.1 (Reads.ofState (seen X W ci σt' y').m) mv) y' ps') mv ∧
        AspFacts X ma Zn' σt' (excVn psT ps' npin vn) ar seg st psT cur step y'.1 y'.2.1 y'.2.2.1 ∧
        ¬ BeamcProofs.CertCheck.MovedWords.isNcBar ps' y'.2.1.epoch.val) ∨
      (CohAtP (CutEnvV X entryCsr' pin ma Zn' (barPin ps' npin fz y'.2.1 (Reads.ofState (seen X W ci σt' y').m) mv) y' ps')
          Zn' (Reads.ofState (seen X W ci σt' y').m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') cm ma
          (excVn psT ps' npin vn) fz ps'.lits (y'.1, y'.2.1) ∧
        (∀ x w, npin x = some w → fz x = some w) ∧
        (∀ x w, mv x = some w → npin x = none → fz x = some w) ∧
        BeamcProofs.CertCheck.FactDefs.FactsKept st y'.2.1 ∧
        (∀ m m', ma y.2.1.epoch.val = some m → ma y'.2.1.epoch.val = some m' →
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') ∧
          (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) m).Le
            (BeamcProofs.CertCheck.MovedWords.trim (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') m')))) ∧
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn'

private theorem iter_barrier_not_gc {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {step op imm args} (stp : opt_verify.seg.SymStep)
    (hi : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', certcheck_mach.Ev.Barrier step op imm args, false)))
    (hstp : s.steps.val[cur.step.val]? = some stp) {sp ro ke rm} (hk : stp.kind = .Gc sp ro ke rm) : False := by
  unfold certcheck_mach.next_event_loop.body at hi
  simp only [↓reduceIte, lift, bind_ok] at hi
  split at hi
  · simp at hi
  split at hi
  · simp at hi
  obtain ⟨stp', hidx, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (Std.UScalar.cast .Usize cur.step).val = cur.step.val :=
    Std.UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(Std.UScalar.cast .Usize cur.step).val]? = some stp := by
    rw [hcv]; exact hstp
  have est : s.steps.val[(Std.UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at hi
  dsimp only at hi
  obtain ⟨⟨b, ar1, st1⟩, -, hi⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hi
  change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur',
    certcheck_mach.Ev.Barrier step op imm args, false)) at hi
  split at hi <;> simp at hi

open Classical in
/-- What lifts `CohAtP` and `NodeFacts` across the `apply_src_projs` tail of a collecting barrier. -/
abbrev LiftAsp {World : Type} (X : CutCtx World) (entryCsr' : Nat → BitVec 64)
    (pin : EntryPin) (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (W : SegCalls) (σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (psT ps' : certcheck_mach.path_check.P) (step : Std.U32)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState)
    (cur2 : certcheck_mach.Cursor)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (npin fz mv : Nat → Option (BitVec 64)) : Prop :=
  ∀ (Zn' : BeamcProofs.CertCheck.Region.Zones)
    (arB : BeamcCore.Opt.ssa_sym.sym.Arena) (stB : certcheck_mach.MState)
    (psMid psAsp : certcheck_mach.path_check.P),
    let R' := Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m
    let npinB := barPin ps' npin fz st2 R' mv
    let npinK := fun x => if Pend ps' x then (fz x).or (npin x) else mv x
    psMid.src_proj_words.val = [] →
    psMid.src_projs = psT.src_projs →
    certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
    CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npinB
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn' R'
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
        (excVn psT ps' npin vn) npinK ps'.lits (arB, stB) →
    BeamcProofs.CertCheck.FactDefs.NodeFacts arB stB (excVn psT ps' npin vn) →
    (∀ e ∈ stB.tags.val, ∀ a', arB.nodes.val[e.1.val]? ≠ some (.Load a' stB.epoch)) →
    (∀ e ∈ stB.sizes.val, ∀ a', arB.nodes.val[e.1.val]? ≠ some (.Load a' stB.epoch)) →
    (∀ a x, (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt').stable a = some x →
      a + 8 ≤ 2 ^ 64 ∧ Zn'.heap a 8) →
    (∀ M a x, ma pi ar0 w0 stB.epoch.val = some M →
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt').stable a = some x →
      M.read64 a = BitVec.ofNat 64 x.toNat) →
    (∃ M, ma pi ar0 w0 stB.epoch.val = some M) →
    (∀ t ∈ stB.terms.val, ((wArena arB)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ ty x, excVn psT ps' npin vn t.val = some (ty, x) → ty = .Term) →
    ∃ npinA : Nat → Option (BitVec 64),
      (∀ x w, npinK x = some w → npinA x = some w) ∧
      CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npinB
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn' R'
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
          (excVn psT ps' npin vn) npinA ps'.lits (ar2, st2) ∧
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 (excVn psT ps' npin vn)

set_option maxHeartbeats 800000 in
/-- **`StepSrc.event` at a barrier**, from its two halves: the source's (`src`, `srcPart_barrier`'s
conclusion for every valuation) and the target's (`tgt`). -/
theorem invBody_event_barrier (bgc : BarrierGcGrowsP) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0)
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {i : Nat}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args} (gcG : GcGrows)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (nnv2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    (tgt : BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps')
    (src : ∀ Zn vn npin fz mv, CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1) →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
      AliveIn y.1 psT y.2.1.epoch → BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
      SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
      LiftAsp X entryCsr' pin cm ma W σt' pi ci ar0 w0 psT ps' step ar2 st2 cur2 vn npin fz mv ∧
      ((SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
            (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)) ∧
        NonLeftTvr X pi ps'.src_projs.val ar2 st2 (excVn psT ps' npin vn) σs') ∨
        SrcOff X pi ci ar0 w0 ps' st2.epoch.val
          (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)))
    (mc : MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (pf : PendFree ps' ps'.lits (ar2, st2)) (al : AliveIn ar2 ps' st2.epoch)
    (hctx : σt'.proc.ctxAddr = σt.proc.ctxAddr) (sm : SlotMem (cm pi ar0 w0) st2 σt')
    (tpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  obtain ⟨Zn, vn, npin, hco, hzi, ⟨hpx, vnl, -, nf, mvi, hcp⟩, hpp, ⟨hpf, hal⟩, hsrc, -⟩ := hb
  -- a path whose source is elsewhere has a branch to take first
  replace hsrc := match hsrc with
    | .inl h => h.1
    | .inr ho => (not_srcOff_of_stop (Reads.ofState (seen X W ci σt y).m) hA ht hpc hsg hi
        (.inr (.inr ⟨_, _, _, _, rfl⟩)) ho).elim
  have gEv : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (fun _ _ _ _ _ _ _ _ _ _ h => finishBarrier_grow bgc h) hte
  have faR : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow (Reads.ofState (seen X W ci σt y).m) gcG
      (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  have coh' := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi faR nnv hco
  obtain ⟨Zn', fz, mv, prem, hzi'⟩ := tgt Zn vn npin (valOf_of hsrc hpp vnl nf) coh' hzi
  -- a collecting call's `fz` is on new nodes, which had no pin
  classical
  have new : BeamcProofs.CertCheck.EventBarrier.CPrem (Zn := Zn)
      (hv := BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (Pend ps') (Reads.ofState (seen X W ci σt y).m)
      (Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) Zn'
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0) (excVn psT ps' npin vn) npin fz ps'.lits ar
      X.segs.val[ci.val] st psT cur step ar2 st2 cur2 (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT)
      (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') →
      ∀ x w, fz x = some w → npin x = none ∨ ∃ r, RegHolds st2 r x := by
    intro h x w hf
    obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hasp⟩ :=
      BeamcProofs.CertCheck.EventBarrier.barParts_of hte
    rcases (h vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp).2.1 x w hf with h1 | ⟨-, -, -, hnp, -⟩
    · obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, -, -, -, -, pn, -⟩ := id coh'
      cases hp : npin x with
      | none => exact .inl rfl
      | some w0 =>
        have h2 := (pn x w0 hp).1
        simp only at h2
        omega
    · exact hnp
  have nfE : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 (excVn psT ps' npin vn) :=
    ⟨nf.tagsIn, nf.sizesIn, nf.sizesPos, fun t v h1 h2 => nf.val t v h1 (excVn_term h2)⟩
  let R' := Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m
  let npinB := barPin ps' npin fz st2 R' mv
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  have keepB : ∀ x, Pend ps' x → (∀ j, y.1.nodes.val[x]? ≠ some (.Fresh j)) → npinB x = (fz x).or (npin x) :=
    fun x hx hnf => by
      obtain ⟨_, w, -, -, hw⟩ := (hpp x (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hx)).resolve_left
        fun ⟨j, hj⟩ => hnf j hj
      cases hfzx : fz x with
      | none => simp only [npinB, barPin, if_pos hx, hfzx, hw]; rfl
      | some wf => simp only [npinB, barPin, if_pos hx, hfzx]; rfl
  have hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val :=
    ((BeamcProofs.CertCheck.MovedRec.run_later (Reads.ofState σt.m)
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)).2
      (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo (Reads.ofState σt.m) ht
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi))).1
  have nfSt : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st (excVn psT ps' npin vn) :=
    nfE.keep (BeamcProofs.CertCheck.TagsWalk.iter_factsKept_of_not_gc (Reads.ofState σt.m) hi
      (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
      (fun stp hstp sp ro ke rm hk => by
        have hi' : certcheck_mach.next_event_loop.body X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y.1 y.2.1 y.2.2.1 y.2.2.2.1 true =
            ok (ControlFlow.cont (ar, st, cur, .Barrier step op imm args, false)) := by
          have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
          unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
          rwa [hrun] at hi
        exact (iter_barrier_not_gc stp hi' hstp hk).elim)) pre
  classical
  have ⟨liftAsp, srcRes⟩ := src Zn vn npin fz mv hco hzi mvi hal hpp hsrc
  have hcoB_nf : ∃ npinA : Nat → Option (BitVec 64),
      (∀ x w, npinB x = some w → npinA x = some w) ∧
      BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npinB
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn' R'
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
        (excVn psT ps' npin vn) npinA ps'.lits (ar2, st2) ∧
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar2 st2 (excVn psT ps' npin vn) := by
    rcases prem with ⟨hc_prem, hAsp, _⟩ | ⟨hn_prem, hold, hmv, hfk, _⟩
    · obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hspMid, hasp, hco0⟩ :=
        BeamcProofs.CertCheck.EventBarrier.cohAtP_event_barrier_c (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _)
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) bgc
          (Reads.ofState (seen X W ci σt y).m) _ hte
          (BeamcProofs.CertCheck.Walk.CohAtP.lits_sub
            (cohAtP_excVn coh' (BeamcProofs.CertCheck.CallMove.pendFree_stop
              (Reads.ofState (seen X W ci σt y).m) hi hco.1 hpf))
            (BeamcProofs.CertCheck.WalkRecord.barrier_lits_sub (Reads.ofState (seen X W ci σt y).m) hte))
          fa sia nnv2 fz _ (BeamcProofs.CertCheck.Walk.pendStable_walkEnvS fun _ h => h.2.2) hc_prem hMv
      obtain ⟨hpreB2, hovB2, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
      have hnoB : arB.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨hpreB2, hovB2⟩ fa.2.2.1
      have nfB := nodeFacts_of_barParts (Reads.ofState σt.m) bp hMv coh'.2.1 nfSt hnoB
      obtain ⟨hTags0, hSizes0, hZone, hMem, hHasMem, hTermTy⟩ :=
        hAsp vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp
      obtain ⟨npinA0, moreA0, hcoA0, nf2⟩ :=
        liftAsp Zn' arB stB psMid psAsp hpw0 hspMid hasp hco0 nfB
          hTags0 hSizes0 hZone hMem hHasMem hTermTy
      let npinA : Nat → Option (BitVec 64) := fun x => (npinB x).or (npinA0 x)
      have hcoA : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npinB
          (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn' R'
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
          (excVn psT ps' npin vn) npinA ps'.lits (ar2, st2) :=
        CohAtP.repin hcoA0 (fun x w hx => by
          cases hbx : npinB x with
          | none =>
            simp only [npinA, hbx, Option.none_or] at hx
            exact .inl hx
          | some wb =>
            simp only [npinA, hbx, Option.some_or, Option.some.injEq] at hx
            subst hx
            rcases barPin_cases sia hbx with ⟨hp, hx⟩ | hf | ⟨hn, hnr, hx⟩ | ⟨hp, hnr, hn, hm⟩
            · exact .inl (moreA0 x wb (by simp only [hp, ↓reduceIte]; exact hx))
            · exact .inr hf
            · have hnp_or_hr : npin x = none ∨ ∃ r, RegHolds st2 r x := by
                rcases (hc_prem vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp).2.1 x wb hx with h1 | ⟨-, -, -, hnp, -⟩
                · obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, -, -, -, -, pn, -⟩ := id coh'
                  cases hp' : npin x with
                  | none => exact .inl rfl
                  | some w0 => have h2 := (pn x w0 hp').1; simp only at h2; omega
                · exact hnp
              rcases hnp_or_hr with hnp | hr
              · rw [hnp] at hn; cases hn
              · exact absurd hr hnr
            · exact .inl (moreA0 x wb (by simp only [hp, ↓reduceIte]; exact hm)))
      exact ⟨npinA, fun x w hx => by simp only [npinA, hx, Option.some_or], hcoA, nf2⟩
    · exact ⟨npinB, fun _ _ h => h, hn_prem.repin (barPin_kept sia hold hmv), nfSt.keep hfk gEv.1⟩
  obtain ⟨npinA, moreA, hcoB, nf2⟩ := hcoB_nf
  let npinM := pinSlots ar2 st2 R' pin.sp npinA
  have keepM : ∀ x, Pend ps' x → (∀ j, y.1.nodes.val[x]? ≠ some (.Fresh j)) → npinM x = (fz x).or (npin x) :=
    fun x hx hnf => by
      obtain ⟨_, w, -, -, hw⟩ := (hpp x (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hx)).resolve_left
        fun ⟨j, hj⟩ => hnf j hj
      cases hfzx : fz x with
      | none =>
        have hB : npinB x = some w := by simp only [npinB, barPin, if_pos hx, hfzx, hw]; rfl
        simp only [npinM, pinSlots_of (moreA _ _ hB), hfzx, hw, Option.none_or]
      | some wf =>
        have hB : npinB x = some wf := by simp only [npinB, barPin, if_pos hx, hfzx]; rfl
        simp only [npinM, pinSlots_of (moreA _ _ hB), hfzx, Option.some_or]
  have hcoS := CohAtP.imp
    (Q := CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' npinM
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fun _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins (fun _ _ hw => pinSlots_of (moreA _ _ hw)), h.2.known.2⟩ }⟩)
    (cohAtP_pinSlots fa.1 hcoB (fun _ h => h.1.1.2.1))
  obtain ⟨npinC, moreC, hcpC, hcoM⟩ := cohAtP_pinCur hcoS al
    (P' := fun np => CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn' np
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fun _ hm _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins hm, h.2.known.2⟩ }⟩)
  have mviM := (mc Zn vn npin (excVn psT ps' npin vn) Zn' npinC (valOf_of hsrc hpp vnl nf) hco hzi mvi hcoM
    (fun r x h => by
      by_cases hp : Pend ps' x
      · rcases hpp x (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hp) with ⟨_, _⟩ | ⟨_, w, -, -, hw⟩
        · cases hfo : (fz x).or (npin x) with
          | some wf => exact ⟨wf, moreC _ _ (pinSlots_of (moreA _ _ (by simp only [npinB, barPin, if_pos hp, hfo])))⟩
          | none => exact ⟨R'.reg (Classical.choose (show ∃ r, RegHolds st2 r x from ⟨r, h⟩)),
              moreC _ _ (pinSlots_of (moreA _ _ (by simp only [npinB, barPin, if_pos hp, hfo, dite_eq_left (show ∃ r, RegHolds st2 r x from ⟨r, h⟩)])))⟩
        · cases hfzx : fz x with
          | none => exact ⟨w, moreC _ _ (pinSlots_of (moreA _ _ (by simp only [npinB, barPin, if_pos hp, hfzx, hw]; rfl)))⟩
          | some wf => exact ⟨wf, moreC _ _ (pinSlots_of (moreA _ _ (by simp only [npinB, barPin, if_pos hp, hfzx]; rfl)))⟩
      · exact ⟨R'.reg (Classical.choose (show ∃ r, RegHolds st2 r x from ⟨r, h⟩)),
          moreC _ _ (pinSlots_of (moreA _ _ (by simp only [npinB, barPin, if_neg hp, dite_eq_left (show ∃ r, RegHolds st2 r x from ⟨r, h⟩)])))⟩)
    (fun e he hfac h8 hsp => let ⟨b, hb⟩ := pinSlots_mem_held (npin := npinA) (R := R') (sp := pin.sp) he hfac h8 hsp
      ⟨b, moreC _ _ hb⟩) hcp
    (fun hng => by
      have hgc : st2.epoch ∈ ps'.gc_epochs.val := by
        rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs hte).2.2.1 step op imm args rfl]; simp
      rcases hng with hnot | hnc
      · exact (hnot hgc).elim
      · rcases prem with ⟨_, _, hnotnc⟩ | ⟨hn_prem, hold, -, -, hvle⟩
        · exact (hnotnc hnc).elim
        · exact fun m m' hm hm' => ⟨fun x w hx => moreC _ _ (pinSlots_of (moreA _ _ (by
            by_cases hp : Pend ps' x
            · simp only [npinB, barPin, if_pos hp, hx, hold x w hx, Option.some_or]
            · simp only [npinB, barPin, if_neg hp]
              by_cases hr : ∃ r, RegHolds st2 r x
              · rw [dif_pos hr]
                obtain ⟨_, _, _, _, E1, ρ1, _, hc1, -, -, -, -, -, -, -, -, -, pn1, -⟩ := hn_prem
                have hreg := hc1.hm.regs _ _ (Classical.choose_spec hr)
                have hfz := (pn1 x w (hold x w hx)).2
                exact congrArg some (hreg.trans hfz)
              · rw [dif_neg hr, if_pos (by simp [hx])]
                exact hold x w hx))), hvle m m' hm hm'⟩)).of_le (vn' := excVn psT ps' npin vn) fun _ _ h => excVn_some h
  have srcM : (SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npinC) ∧
      NonLeftTvr X pi ps'.src_projs.val ar2 st2 (excVn psT ps' npin vn) σs') ∨
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npinC := by
    rcases srcRes with ⟨hs, tvr'⟩ | ho
    · exact .inl ⟨hs.mono_rv fun _ _ ⟨w, hw, hl⟩ => ⟨w, moreC _ _ (pinSlots_of (moreA _ _ hw)), hl⟩, tvr'⟩
    · exact .inr (ho.mono_pin fun _ _ hw => moreC _ _ (pinSlots_of (moreA _ _ hw)))
  exact ⟨Zn', excVn psT ps' npin vn, npinC, hcoM, hzi',
    ⟨hpx.trans hctx.symm, vnLane_excVn vnl, sm, nf2, mviM, hcpC⟩,
    (hpp.keep pre fun _ _ _ => rfl).of_push gEv.1 hps.1 hps.2 (fun z hz hnf => by
      have hnfY : ∀ j, y.1.nodes.val[z]? ≠ some (.Fresh j) := fun j hj =>
        hnf j (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj)
      obtain ⟨_, w, -, -, hw⟩ := (hpp z (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 hz)).resolve_left
        fun ⟨j, hj⟩ => hnfY j hj
      cases hfzy : fz z with
      | none => rw [hw]; exact moreC z w (by change npinM z = some w; rw [keepM z hz hnfY, hfzy, hw]; rfl)
      | some wf =>
        rcases prem with hc_prem | ⟨-, hold⟩
        · obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, bp, hpw0, hasp⟩ :=
            BeamcProofs.CertCheck.EventBarrier.barParts_of hte
          rcases (hc_prem.1 vals ar1 res terms arB stB psMid psAsp bp hpw0 hasp).2.1 z wf hfzy with h1 | ⟨k, hk, -⟩
          · obtain ⟨-, -, -, -, _, _, _, -, -, -, -, -, -, -, -, -, -, pn, -⟩ := id coh'
            have h2 := (pn z w hw).1
            simp only at h2
            omega
          · cases hnd : ar.nodes.val[z]? with
            | none => simp [BeamcProofs.RouteB.Checker.MachInv.wArena, hnd] at hk
            | some nd =>
              simp only [BeamcProofs.RouteB.Checker.MachInv.wArena, List.getElem?_map, hnd,
                Option.map_some, Option.some.injEq] at hk
              cases nd with
              | Fresh j => exact (hnf j hnd).elim
              | Opaque _ _ _ =>
                dsimp only [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                  BeamcProofs.RouteB.Checker.MachInv.decodeLeaf] at hk
                split at hk
                · simp at hk
                · split at hk
                  · simp at hk
                  · split at hk <;> simp [BeamcProofs.SsaSym.W.ofExtracted] at hk
              | _ =>
                simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
                  BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
                  BeamcProofs.SsaSym.W.ofExtracted] at hk
        · have e := Option.some.inj ((hold.1 z w hw).symm.trans hfzy)
          subst e
          rw [hw]; exact moreC z w (by change npinM z = some w; simp only [keepM z hz hnfY, hfzy, hw, Option.some_or])),
    ⟨pf, al⟩, srcM, tpc⟩

/-! ## Every event -/

/-- What a branch event is given (`invBody_branch`'s premises). -/
structure BranchPrem (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (pw : BeamcProofs.CertCheck.PendPin.Rets) (W : SegCalls) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (σs σs' : State World)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) (cc : Std.U32)
    (taken : Bool) : Prop where
  src : σs' = σs
  arm : BeamcProofs.CertCheck.CutChecked.ArmTaken X entryCsr pin σt s choices y
  cnd : ∀ stp cond th el, s.steps.val[y.2.2.1.step.val]? = some stp → stp.kind = .Branch cond th el →
    BeamcProofs.CertCheck.EvalStable.MachTree (wArena y.1) cond.val ∧
      isFlagsLeaf ((wArena y.1)[cond.val]?) = false
  nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena y'.1)
  facts : BranchFactsAt X entryCsr pin c W cm ma pw pi ci ar0 w0 σs σt y psT cc taken y'.2.1
  hop : BranchHop X W pin ci σt σt' y y'

/-- What every event that opens an epoch is given on the target's side, besides its valuation. -/
structure OpenPrem (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (ps' : certcheck_mach.path_check.P) : Prop where
  pf : PendFree ps' ps'.lits (y'.1, y'.2.1)
  al : AliveIn y'.1 ps' y'.2.1.epoch
  ctxAddr : σt'.proc.ctxAddr = σt.proc.ctxAddr
  tgt : TgtPc X W pin ci σt' y'

/-- **A barrier and a `Gc` event open a slot**: each raises the epoch. -/
theorem event_opens (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {psT ps' : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (h : (∃ a o im xs, ev = .Barrier a o im xs) ∨ ∃ k, ev = .Gc k) : slotOf st2 ≠ slotOf y.2.1 := by
  intro same
  obtain ⟨s1, stop⟩ := BeamcProofs.CertCheck.SlotRun.iter_slot_of R hi fun _ =>
    BeamcProofs.CertCheck.SlotRun.event_nobad hi hte
  obtain ⟨_, -, -, gcep⟩ := stop rfl
  have epz : st2.epoch.val = y.2.1.epoch.val := congrArg Prod.fst same
  have le1 : y.2.1.epoch.val ≤ st.epoch.val := by
    rcases s1 with ⟨e, -⟩ | l
    · exact Nat.le_of_eq e.symm
    · exact Nat.le_of_lt l
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨k, rfl⟩
  · have := BeamcProofs.CertCheck.SlotRun.event_barrier_epoch R hte
    omega
  · have l1 : y.2.1.epoch.val < st.epoch.val := gcep rfl k rfl
    have e2 : st2 = st := BeamcProofs.CertCheck.SlotRun.event_state hte (by simp)
    rw [e2] at epz
    omega

/-- **`StepSrc.event`** for one accepted path: whatever event restarts the walk, `InvBody` holds after it.
The premises are asked only of the event that happened. -/
theorem invBody_event (gcG : GcGrows) (bgc : BarrierGcGrowsP) {X : CutCtx World}
    {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {ev : certcheck_mach.Ev}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (nobad : ∀ k, ev ≠ .Bad k) (nofail : ∀ a b d, ev ≠ .Fails a b d)
    -- the function's and the linked program's static facts
    (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    -- the prophecy `cm`, right at a slot the event opens
    (opens : slotOf st2 ≠ slotOf y.2.1 → SlotMem (cm pi ar0 w0) st2 σt')
    -- the event's own premises
    (br : ∀ a cc t, ev = .Branch a cc t → entryCsr' = entryCsr ∧ BranchPrem X entryCsr pin c (cm pi ar0 w0)
      (ma pi ar0 w0) (pw pi ar0 w0) W
        pi ci ar0 w0
      σs σs' σt σt' X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT cc t)
    (op : (∀ a cc t, ev ≠ .Branch a cc t) → OpenPrem X W pin ci σt σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (mv : (∀ a cc t, ev ≠ .Branch a cc t) → MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (gc : ∀ k, ev = .Gc k → σs' = σs ∧ GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (bar : ∀ step o imm args, ev = .Barrier step o imm args →
      BeamcProofs.CertCheck.Walk.InArena (ar2, st2) ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar) ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2) ∧
      BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
        X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' ∧
      ∀ Zn vn npin fz mv, CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
          (Reads.ofState (seen X W ci σt y).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
              (y.1, y.2.1) →
        BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
        MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
        AliveIn y.1 psT y.2.1.epoch → BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
        SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
        LiftAsp X entryCsr' pin cm ma W σt' pi ci ar0 w0 psT ps' step ar2 st2 cur2 vn npin fz mv ∧
        ((SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
                (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv)) ∧
          NonLeftTvr X pi ps'.src_projs.val ar2 st2 (excVn psT ps' npin vn) σs') ∨
          SrcOff X pi ci ar0 w0 ps' st2.epoch.val
            (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) mv))) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  have R0 : Reads := Reads.ofState σt.m
  rcases event_cases hte nobad nofail with ⟨a, o, im, xs, rfl⟩ | ⟨k, rfl⟩ | ⟨a, cc, t, rfl⟩
  · have sm := opens (event_opens R0 hi hte (.inl ⟨_, _, _, _, rfl⟩))
    obtain ⟨sia, nnv, nnv2, tgt, src⟩ := bar a o im xs rfl
    obtain ⟨pf, al, hctx, tpc⟩ := op (by simp)
    exact invBody_event_barrier bgc hA gcG ht hpc hsg hb hi hte fa sia nnv nnv2 tgt src (mv (by simp)) pf al hctx sm tpc
  · have sm := opens (event_opens R0 hi hte (.inr ⟨_, rfl⟩))
    obtain ⟨rfl, tgt⟩ := gc k rfl
    obtain ⟨pf, al, hctx, tpc⟩ := op (by simp)
    have g := BeamcProofs.CertCheck.Walk.grow_trans
      (BeamcProofs.CertCheck.CutWalk.walkRun_grow (Reads.ofState (seen X W ci σt y).m) gcG (barGrows gcG)
        ((WalkRun.refl (ps0 := psT)).iter hi) (.inr fun _ h => by cases h))
      (tgt_event_grow (barGrows gcG) hte)
    exact invBody_event_gc gcG hA ht hpc hsg hb hi hte (BeamcProofs.CertCheck.Walk.facts_back' g fa) fa lk lf
      termL tgt (mv (by simp)) pf al hctx sm tpc
  · obtain ⟨rfl, rfl, arm, cnd, nnv, facts, hop⟩ := br a cc t rfl
    have sm : SlotMem (cm pi ar0 w0) st2 σt' := by
      by_cases e : slotOf st2 = slotOf y.2.1
      · obtain ⟨_, _, _, -, -, ⟨-, -, sm, -⟩, -⟩ := id hb
        have h : (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m.mem
            = σt.m.mem := congrArg Reads.mem hop.reads
        rw [BeamcProofs.CertCheck.SlotRun.seen_mem] at h
        exact sm.same e h
      · exact opens e
    exact invBody_branch gcG hA ht hpc hsg hb hi hte fa arm cnd nnv facts hop sm

end BeamcProofs.CertCheck.CutWalk
