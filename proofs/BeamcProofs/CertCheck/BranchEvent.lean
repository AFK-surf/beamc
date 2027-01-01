import BeamcProofs.CertCheck.GcClose
import BeamcProofs.CertCheck.SrcOff
import BeamcProofs.CertCheck.CutChecked
import BeamcProofs.CertCheck.FactVal

/-!
# The branch event keeps the invariant (EVENT-STEP; LV)

At a `Branch` step the walk substitutes the condition, records its facts and stops; `tgt_event` pushes the
literal `(c, taken)` and restarts. The machine only takes the arm: its registers, flags and memory stay.

* `iter_branch_event`: what the iteration did.
* `cohAtP_branch_lit`: the pushed literal is true, since the walk's arm is the machine's (`ArmTaken`), and
  reaches only live value nodes.
* `invBody_branch`: the whole `InvBody` after the event, from what the machine's arm keeps (`BranchHop`).

A `Fails` event does not occur: `segprod` gives no step a failure test (`step_fails_none`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.EvalStable (MachTree evalC)
open BeamcProofs.CertCheck.LiveWalk (Cov LitsRL RL)
open BeamcProofs.CertCheck.PendPin (Pend PendFree PendPinned)
open BeamcProofs.CertCheck.CutChecked (ArmTaken)
open BeamcProofs.CertCheck.FactDefs (NodeFacts FactsKept)
open BeamcProofs.CertCheck.FactVal (branchFacts_obj nodeFacts_branch)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- An epoch's facts with what is known of its view replaced. -/
theorem epochEnv_known {con : BeamcProofs.Spec.Mem} {Av : Nat → Prop} {e : Nat}
    {ma : BeamcProofs.SsaSym.W.Openings} {Vw Vw' : BeamcProofs.Sim.HeapView → Prop}
    {E : BeamcProofs.SsaSym.W.WEnv} (m : BeamcProofs.CertCheck.Walk.EpochEnv con Av e ma Vw E) (k : Vw' E.view) :
    BeamcProofs.CertCheck.Walk.EpochEnv con Av e ma Vw' E :=
  ⟨m.epoch, m.mem, m.view, m.sees, m.live, k⟩

/-- `CohAtP.imp` where the implication may read the coherent valuation: its literals, its live nodes and its pins. -/
theorem cohAtP_imp_coh {P Q : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState}
    (c : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits a)
    (h : ∀ E ρ φ, Coh Zn R a.1 a.2 E ρ φ → LitsTrue ρ lits → Cov E.live a.1 a.2 →
      BeamcProofs.CertCheck.Walk.Pinned pin a.1.nodes.val.length ρ → E.valNode = vn → P E → Q E) :
    BeamcProofs.CertCheck.Walk.CohAtP Q Zn R hv cm ma vn pin lits a :=
  let ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, hp⟩ := c
  ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, h E ρ φ hc lt cv pn evn hp⟩

/-- **What a branch's new terms are** (`name_field`): each term of `st'` that was none of `st` is a node of the walk's
own whose word represents a term, of which the state's facts are true. -/
def NewTerms (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st st' : certcheck_mach.MState) (E : WEnv)
    (ρ : Nat → BitVec 64) : Prop :=
  ∀ t ∈ st'.terms.val, t ∉ st.terms.val →
    WordNode ar t.val ∧ ∃ x, BeamcProofs.Sim.FullRepr E.view (ρ t.val) x ∧ BeamcProofs.CertCheck.FactDefs.ObjFacts st' t x

/-- The pins `npin`, and each new term of `st'` pinned to its word. -/
noncomputable def termPins (npin : Nat → Option (BitVec 64)) (st st' : certcheck_mach.MState) (ρ : Nat → BitVec 64)
    (n : Nat) : Option (BitVec 64) :=
  open Classical in if ∃ t ∈ st'.terms.val, t ∉ st.terms.val ∧ t.val = n then some (ρ n) else npin n

theorem termPins_le {npin : Nat → Option (BitVec 64)} {st st' : certcheck_mach.MState} {ρ : Nat → BitVec 64} {n : Nat}
    (pn : BeamcProofs.CertCheck.Walk.Pinned npin n ρ) : ∀ x w, npin x = some w → termPins npin st st' ρ x = some w := by
  intro x w h
  unfold termPins
  split
  · rw [(pn x w h).2]
  · exact h

theorem termPins_pinned {npin : Nat → Option (BitVec 64)} {st st' : certcheck_mach.MState} {ρ : Nat → BitVec 64} {n : Nat}
    (pn : BeamcProofs.CertCheck.Walk.Pinned npin n ρ) (below : ∀ t ∈ st'.terms.val, t.val < n) :
    BeamcProofs.CertCheck.Walk.Pinned (termPins npin st st' ρ) n ρ := by
  intro x w h
  unfold termPins at h
  split at h
  · rename_i e
    obtain ⟨t, ht, -, rfl⟩ := e
    exact ⟨below t ht, Option.some.inj h⟩
  · exact pn x w h

/-- **`ViewFacts` across a branch**: its new fact holds of the term an unpaired result's pin represents, and a new term
is one at its pin (`NewTerms`). -/
theorem viewFacts_branch {f : BeamcCore.Opt.ssa.SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {c : U32} {taken : Bool} (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st'))
    {E : WEnv} {ρ : Nat → BitVec 64} {m : BeamcProofs.Sim.Memory} (pv : PathVal (wArena ar) E ρ)
    (lt : LitTrue ρ c.val taken) (hm : E.memAt st.epoch.val = some m)
    (vw : ∀ a y, E.view.stable a = some y → BeamcProofs.Sim.Memory.words m a = some y)
    {n : Nat} (pn : BeamcProofs.CertCheck.Walk.Pinned npin n ρ) (k : ViewFacts f Zn npin ar st E.view)
    (nt : NewTerms ar st st' E ρ) : ViewFacts f Zn (termPins npin st st' ρ) ar' st' E.view := by
  have h0 := h
  obtain ⟨rfl, t, z, tm, est, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape h0
  refine ⟨k.1, fun b hb => ?_⟩
  by_cases old : b ∈ st.terms.val
  swap
  · obtain ⟨wn, x, hr, ho⟩ := nt b hb old
    exact .inr ⟨wn, _, x, if_pos ⟨b, hb, old, rfl⟩, hr, ho⟩
  rcases k.2 b old with hu | ⟨hf, w, x, hw, hr, ho⟩
  · exact .inl hu
  · refine .inr ⟨hf, w, x, termPins_le pn _ _ hw, hr, branchFacts_obj h pv lt hm vw (fun _ => ?_) ho⟩
    rw [(pn _ _ hw).2]
    exact hr

/-- Closes a leaf of `next_event`'s body that cannot be the event asked for. -/
local macro "other_ev " h:ident : tactic =>
  `(tactic| (exfalso; have e := Result.ok_injective $h; simp at e))

/-- **What an iteration that stops at a `Branch` event did**: the step at the cursor is a branch, the
literal's node is its condition's substitution, the polarity the choice's, and the walk goes on at that arm. -/
theorem iter_branch_event {s : opt_verify.seg.Segment} {choices : Slice U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {step c : U32} {taken : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', .Branch step c taken, false))) :
    ∃ stp cond th el ch ar1 st1, s.steps.val[cur.step.val]? = some stp ∧ stp.kind = .Branch cond th el ∧
      choices.val[cur.choice.val]? = some ch ∧ certcheck_mach.subst ar st cond = ok (c, ar1, st1) ∧
      c ≠ ssa_sym.sym.NONE ∧ certcheck_mach.branch_facts ar1 st1 c taken = ok (ar', st') ∧
      taken = decide (ch.val = 0) ∧ cur'.step = if taken then th else el := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · other_ev h
  split at h
  · other_ev h
  obtain ⟨stp, hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, estp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hch : (UScalar.cast .Usize cur.choice).val = cur.choice.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hstp : s.steps.val[cur.step.val]? = some stp := by
    rw [← hcv, List.getElem?_eq_getElem hlt, ← estp]
  split at h
  case h_1 hk =>
    split at h
    · split at h
      · other_ev h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · other_ev h
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · other_ev h
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        other_ev h
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = _ at h
        split at h
        · other_ev h
        · other_ev h
    · obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = _ at h
      split at h
      · other_ev h
      · other_ev h
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · other_ev h
    · other_ev h
  case h_3 op imm args hk =>
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · other_ev h
      -- CMP-OPERANDS: both operands are terms
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      swap
      · other_ev h
      obtain ⟨⟨b1, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = _ at h
      split at h
      · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        other_ev h
      · other_ev h
    obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · other_ev h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · other_ev h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    other_ev h
  case h_4 k ro ke rm hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · other_ev h
    · other_ev h
  case h_5 cond th el hk =>
    split at h
    · other_ev h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · other_ev h
    obtain ⟨i8, hi8, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · other_ev h
    rename_i hne
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hcl, hcx⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi8
    have hci : choices.val[cur.choice.val]? = some i8 := by
      rw [← hch, List.getElem?_eq_getElem hcl, ← hcx]
    have hd : decide (i8 = 0#u32) = decide (i8.val = 0) := by
      have : i8 = 0#u32 ↔ i8.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
      simp only [this]
    have fin : ar2 = ar' ∧ st2 = st' ∧ cc = c ∧ decide (i8 = 0#u32) = taken ∧
        cur'.step = if taken then th else el := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq, certcheck_mach.Ev.Branch.injEq] at e
        have et : decide (i8 = 0#u32) = taken := by simpa [h80] using e.2.2.2.1.2.2
        refine ⟨e.1, e.2.1, e.2.2.2.1.2.1, et, ?_⟩
        rw [← et, ← e.2.2.1]
        simp [h80]
    obtain ⟨rfl, rfl, rfl, rfl, hcs⟩ := fin
    exact ⟨stp, cond, th, el, i8, ar1, st1, hstp, hk, hci, hs, hne, hb, hd, hcs⟩
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h
    · other_ev h
    · other_ev h
  case h_7 hk =>
    obtain ⟨o, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · other_ev h
    obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · other_ev h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · other_ev h
    other_ev h

/-- `branch_facts` reads the condition's node. -/
theorem branchFacts_lt {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {c : U32} {taken : Bool} (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) :
    c.val < ar.nodes.val.length := by
  unfold certcheck_mach.branch_facts at h
  obtain ⟨n, hn, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.ArenaOk.get_ok hn)).1

/-- **The substituted condition has the arm's polarity** wherever the condition has it. -/
theorem litTrue_of_arm (R : Reads) {Zn : BeamcProofs.CertCheck.Region.Zones}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState} {cond c : U32} {taken : Bool}
    (hs : certcheck_mach.subst ar st cond = ok (c, ar1, st1)) (hne : c ≠ ssa_sym.sym.NONE)
    (mt : MachTree (wArena ar) cond.val) (nf : isFlagsLeaf ((wArena ar)[cond.val]?) = false) {E ρ φ}
    (hc : Coh Zn R ar1 st1 E ρ φ) (ev : evalC (wArena ar) E ρ R cond.val = BeamcProofs.Sim.boolWord taken) :
    LitTrue ρ c.val taken := by
  obtain ⟨ss, good⟩ := substS R hs
  have hlen : cond.val < ar.nodes.val.length := by
    cases mt with
    | mk hw _ _ _ _ => simpa [wArena] using (List.getElem?_eq_some_iff.mp hw).1
  have gv := (good hne).2 (MachTree.mono (wArena_prefix ss.1.1.1) mt) E ρ φ hc
  unfold GoodV at gv
  rw [wArena_getElem?_of_lt ss.1.1.1 hlen, if_neg (by rw [nf]; decide)] at gv
  unfold LitTrue
  rw [gv, ← ev]
  unfold evalC
  exact BeamcProofs.CertCheck.EvalStable.evalW_stable (wArena_prefix ss.1.1.1) mt (cond.val + 1) (by omega)

/-- **A valuation at which the branch's literal is true**, with the pins: `cohAtP_branch_lit` without the facts the
branch records (`SrcOff.srcPart_of_branch` reads it before they are asked). -/
theorem cohAtP_branch_true {P : WEnv → Prop} (hP : BeamcProofs.CertCheck.Walk.FrameStable P) (R : Reads)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pin : Nat → Option (BitVec 64)}
    {lits : certcheck_word.Lits} {ar ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 st2 : certcheck_mach.MState} {cond c : U32} {taken : Bool}
    (hs : certcheck_mach.subst ar st cond = ok (c, ar1, st1)) (hne : c ≠ ssa_sym.sym.NONE)
    (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2))
    (c0 : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar2)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    (mt : MachTree (wArena ar) cond.val) (nf : isFlagsLeaf ((wArena ar)[cond.val]?) = false)
    (arm : ∀ E ρ φ, Coh Zn R ar st E ρ φ → P E →
      evalC (wArena ar) E ρ R cond.val = BeamcProofs.Sim.boolWord taken) :
    ∃ E ρ, PathVal (wArena ar2) E ρ ∧ LitTrue ρ c.val taken ∧
      BeamcProofs.CertCheck.Walk.Pinned pin ar2.nodes.val.length ρ := by
  obtain ⟨rfl, t, z, tm, crb, rfl, -⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, -, -, pn, -, hp⟩ :=
    BeamcProofs.CertCheck.Walk.cohAtP_substR hP R hs c0 fa nnv
  exact ⟨E, ρ, hc.pv, litTrue_of_arm R hs hne mt nf hc (arm E ρ φ (Coh.back (substS R hs).1.1 hc) hp), pn⟩

/-- **The coherent valuation across a branch, with its literal**: the machine's condition has the polarity
`taken` (`arm`), so the literal pushed is true; it reaches only live value nodes (`rl_of_subst`). `facts`:
BRANCH-FACTS, asked where the literal is true. -/
theorem cohAtP_branch_lit {P : WEnv → Prop} (hP : BeamcProofs.CertCheck.Walk.FrameStable P) (R : Reads)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pin : Nat → Option (BitVec 64)}
    {lits lits' : certcheck_word.Lits} {ar ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 st2 : certcheck_mach.MState} {cond c : U32} {taken : Bool}
    (hs : certcheck_mach.subst ar st cond = ok (c, ar1, st1)) (hne : c ≠ ssa_sym.sym.NONE)
    (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2))
    (hl : lits'.v.val = lits.v.val ++ [(c, taken)])
    (c0 : BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar2)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2))
    (mt : MachTree (wArena ar) cond.val) (nf : isFlagsLeaf ((wArena ar)[cond.val]?) = false)
    (arm : ∀ E ρ φ, Coh Zn R ar st E ρ φ → P E →
      evalC (wArena ar) E ρ R cond.val = BeamcProofs.Sim.boolWord taken)
    (facts : ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → LitTrue ρ c.val taken → RL E.live ar1 c.val → P E →
      BeamcProofs.CertCheck.Walk.Pinned pin ar1.nodes.val.length ρ → E.valNode = vn → E.cmpMem = cm →
      E.memAt = ma → BeamcProofs.CertCheck.Extend.OpqFree E → Cov E.live ar1 st1 → LitsTrue ρ lits →
      LitsRL E.live ar1 lits → E.view.Le hv →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2) :
    BeamcProofs.CertCheck.Walk.CohAtP P Zn R hv cm ma vn pin lits' (ar2, st2) := by
  have hlt := branchFacts_lt hb
  obtain ⟨rfl, t, z, tm, crb, rfl, grown⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hb
  have ss := (substS R hs).1
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn, rc, hp⟩ :=
    BeamcProofs.CertCheck.Walk.cohAtP_substR hP R hs c0 fa nnv
  have rl := BeamcProofs.CertCheck.LiveWalk.rl_of_subst rc mt ss.1.1.1
  have cv2 := BeamcProofs.CertCheck.LiveWalk.cov_branchFacts hb cv rl
  -- the literal is true: the substitution's result has the condition's word
  have true1 := litTrue_of_arm R hs hne mt nf hc (arm E ρ φ (Coh.back ss.1 hc) hp)
  have each : ∀ {Q : U32 × Bool → Prop}, (∀ p ∈ lits.v.val, Q p) → Q (c, taken) →
      ∀ p ∈ lits'.v.val, Q p := by
    intro Q h1 h2 p hp
    rw [hl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h1 p hp
    · rw [List.mem_singleton] at hp; subst hp; exact h2
  exact ⟨ba, bm, ⟨rb.1, grown.below rb.2.1, rb.2.2⟩, each lb hlt, E, ρ, φ,
    ⟨hc.pv, hc.fv, ⟨hc.hm.regs, hc.hm.flags, hc.hm.mem, hc.hm.facts, hc.hm.view⟩, hc.noOvf, hc.small, hc.mem8,
      facts E ρ φ hc true1 rl hp pn evn ecm ema opq cv lt ll vw, hc.memSpCtx⟩, opq, cv2, each lt true1, each ll rl, vw, ci, ecm, ema, evn, pn, hp⟩

/-- **What `InvBody` knows of its own value map and pins** at `y`: the source side reads `vn` (`ValLinkV`, so a
value node means its source value) and the pending results are pinned to the words their calls return. An
arbitrary `vn` a coherent valuation admits is no use at a moving collection: `Coh` leaves the lanes free, and
one that calls every value node a raw word has no valuation after it (`ValNodeFree.gcMach_fixes`; P3). `ValLinkV`
fixes a node's value, not its lane tag; `VnLane` does (reviewer B, 12-22: `TermLane` at a collection reads it). The
tag and size facts of the state are true of those values (`NodeFacts`). -/
def ValOf (X : CutCtx World) (c : Nat) (σs : State World) (hv : BeamcProofs.Sim.HeapView) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (pw : BeamcProofs.CertCheck.PendPin.Rets)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) (npin : Nat → Option (BitVec 64)) : Prop :=
  SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val (LeftWord hv npin) ∧
    BeamcProofs.CertCheck.PendPin.PendPinned pw.word y.1 psT npin ∧
    -- the value map at the pending results: `PendVal`'s half, from either case of `SrcPart`
    ((∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0) → ∀ x, Pend psT x →
      (∃ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (j : Std.U32), arS.nodes.val[x]? = some (.Fresh j)) ∨
        ∃ k, vn x = (pw.val k).map fun v => (valLane v, v)) ∧
    BeamcProofs.CertCheck.VnLane.VnLane vn ∧ NodeFacts y.1 y.2.1 vn

/-- `InvBody`'s own value map and pins satisfy `ValOf`. -/
theorem valOf_of {X : CutCtx World} {c : Nat} {σs : State World} {hv : BeamcProofs.Sim.HeapView}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val (LeftWord hv npin))
    (pp : BeamcProofs.CertCheck.PendPin.PendPinned pw.word y.1 psT npin)
    (vnl : BeamcProofs.CertCheck.VnLane.VnLane vn) (nf : NodeFacts y.1 y.2.1 vn) :
    ValOf X c σs hv pi ci ar0 w0 pw y psT vn npin := by
  refine ⟨src, pp, ?_, vnl, nf⟩
  rintro ⟨arS0, psS0, wS0, hs⟩ x hx
  rcases src arS0 psS0 wS0 hs with ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, pv, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pv, -⟩
  · rcases pv x hx with ⟨j, hj⟩ | ⟨k, -, -, h⟩
    · exact .inl ⟨_, j, hj⟩
    · exact .inr ⟨k, h⟩
  · rcases pv x hx with ⟨j, hj⟩ | ⟨k, -, -, h⟩
    · exact .inl ⟨_, j, hj⟩
    · exact .inr ⟨k, h⟩

/-- **BRANCH-FACTS at a branch event** (B, Fable 12-22): the new state's tag and size facts are true where the
literal is, asked of the walk's own valuations only: over the machine's zones `Zn`, at `InvBody`'s value map and
pins (`ValOf`), in an environment of the walk (`CutEnvV`: the zone holds the epoch's view, and each base
in `st.terms` is a `Term` value's leaf or a node pinned to a term's word), live at the state's nodes and at the
literal's. `st2` is what `branch_facts` makes of the condition's substitution. And a term the branch adds, a field of
a term's object, represents a term (`NewTerms`). The shape of P1's `StepPrem.branch`.
Proved: `BranchFactsOf.branchFactsAt_of`. -/
def BranchFactsAt (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (W : SegCalls) (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : BeamcProofs.SsaSym.W.Openings)
    (pw : BeamcProofs.CertCheck.PendPin.Rets) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) (cc : Std.U32) (taken : Bool)
    (st2 : certcheck_mach.MState) : Prop :=
  ∀ cond ar1 st1, certcheck_mach.subst y.1 y.2.1 cond = ok (cc, ar1, st1) →
    ∀ ar2, certcheck_mach.branch_facts ar1 st1 cc taken = ok (ar2, st2) → Facts ar2 → ∀ Zn vn npin,
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 pw y psT vn npin → (∀ E ρ φ,
      Coh Zn (Reads.ofState (seen X W ci σt y).m) ar1 st1 E ρ φ →
      LitTrue ρ cc.val taken → RL E.live ar1 cc.val → CutEnvV X entryCsr pin ma Zn npin y psT E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ → E.valNode = vn → E.cmpMem = cm →
      E.memAt = ma → BeamcProofs.CertCheck.Extend.OpqFree E → Cov E.live ar1 st1 → LitsTrue ρ psT.lits →
      LitsRL E.live ar1 psT.lits → E.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2) ∧
    ∀ E ρ, PathVal (wArena ar1) E ρ → LitTrue ρ cc.val taken → CutEnvV X entryCsr pin ma Zn npin y psT E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ → E.valNode = vn → Cov E.live ar1 st2 →
      NewTerms ar1 y.2.1 st2 E ρ

/-- **What the machine's hop at a branch keeps** (`σt` before the `Jcc`, `σt'` after): it reads the same
words, its heap view and zones stay, and it stands at the call of the arm's first step. -/
structure BranchHop (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop where
  -- a branch is no step of a tail resolver's call (`TailStep`), so the walk reads the machine itself
  here : seen X W ci σt y = σt
  reads : Reads.ofState (seen X W ci σt' y').m = Reads.ofState σt.m
  view : (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
    (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
  zones : ∀ Zn, BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn
  ctxAddr : σt'.proc.ctxAddr = σt.proc.ctxAddr
  tgt : TgtPc X W pin ci σt' y'

/-- **`StepSrc.event` at a branch**: the source stays, the target's valuation takes the literal of the arm
the machine took. -/
theorem invBody_branch {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {i : Nat} (gcG : GcGrows) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step cc : Std.U32} {taken : Bool}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Branch step cc taken, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Branch step cc taken) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar2)
    (arm : ArmTaken X entryCsr pin σt X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y)
    (cnd : ∀ stp cond th el, X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp →
      stp.kind = .Branch cond th el →
      MachTree (wArena y.1) cond.val ∧ isFlagsLeaf ((wArena y.1)[cond.val]?) = false)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar2))
    (facts : BranchFactsAt X entryCsr pin c W (cm pi ar0 w0) (ma pi ar0 w0)
        (pw pi ar0 w0) pi ci ar0 w0 σs σt y psT cc taken st2)
    (hop : BranchHop X W pin ci σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    (sm : SlotMem (cm pi ar0 w0) st2 σt')
    (smf : ∀ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P)
      (Es : BeamcProofs.SsaSym.Env) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)),
      BeamcProofs.SsaSym.EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV arS arS vn Es → DeadIsMapGet arS psS psT vn Es →
      BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es arS psS y.2.1.epoch.val →
      ∀ (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64),
        SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
        ((∃ b k, SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS) ∨
          (BeamcProofs.RouteB.Cut.Word.ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧
            BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0)) →
      (∀ w ∈ st2.terms.val, w.val < ar2.nodes.val.length) →
      (∃ Zn' npin',
        BeamcProofs.CertCheck.Walk.CohAtP
          (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn' npin'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
          Zn' (Reads.ofState (seen X W ci σt'
            (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
          vn npin' ps'.lits (ar2, st2) ∧
        BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch) →
      SmfForEs X pi ci ar0 w0 psT Es → SmfForEs X pi ci ar0 w0 ps' Es) :
    InvBodySrc X entryCsr pin c cm ma pw W σs σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' psT := by
  obtain ⟨Zn, vn, npin, hco, hzi, ⟨hpx, vnl, -, nf, mvi, hcp⟩, hpp, ⟨hfr, hal⟩, hsrc, -⟩ := hb
  have here := hop.here
  rw [here] at hco
  unfold BranchFactsAt at facts
  rw [here] at facts
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ay, sy, cy, ey, run⟩ := y
  simp only at hrun
  subst hrun
  obtain ⟨stp, cond, th, el, ch, ar1, st1, hstp, hk, hch, hs, hne, hbf, rfl, -⟩ := iter_branch_event hi
  obtain ⟨mt, nfl⟩ := cnd stp cond th el hstp hk
  -- the event: the literal is pushed, the rest of the record stays
  unfold certcheck_mach.path_check.tgt_event at hte
  obtain ⟨l, hl, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
  obtain ⟨v, -, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
  have e := Result.ok_injective hte
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have hlv : l.v.val = psT.lits.v.val ++ [(cc, decide (ch.val = 0))] := by
    unfold certcheck_word.Lits.push at hl
    obtain ⟨v1, h1, hl⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    rw [← Result.ok_injective hl]
    exact BeamcProofs.Ssa.push_ok _ _ _ h1
  have ss := (substS (Reads.ofState σt.m) hs).1
  obtain ⟨ea, t, z, tm, crb, est, grown⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf
  have pre : ay.nodes.val <+: ar.nodes.val := by rw [ea]; exact ss.1.1.1
  have hep : st.epoch = sy.epoch := by rw [est]; exact ss.1.2.2.2.2.1
  have hterms : st1.terms = sy.terms := ss.1.2.2.2.2.2.2.2.1
  -- the machine goes the path's way here, so the path still has its source
  have hsrc := srcPart_of_branch (Reads.ofState σt.m) gcG ht hpc hsg hi fa
    (by rw [ea]; exact branchFacts_lt hbf)
    (cohAtP_branch_true (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) _
      hs hne hbf hco fa nnv mt nfl
      (fun E ρ φ hc hp => (arm stp ch hstp hch Zn E ρ φ hc hp.1).1 cond th el hk)) hsrc
  have factsV := facts cond ar1 st1 hs ar hbf fa Zn vn npin hzi (valOf_of hsrc hpp vnl nf)
  -- the target's valuation
  have co := cohAtP_branch_lit (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) _
    hs hne hbf hlv hco fa nnv mt nfl
    (fun E ρ φ hc hp => (arm stp ch hstp hch Zn E ρ φ hc hp.1).1 cond th el hk)
    (factsV.1)
  -- the state before the facts are recorded, and what the epoch's memory holds
  have kept1 : FactsKept sy st1 := .of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1
  have hep1 : st1.epoch = sy.epoch := ss.1.2.2.2.2.1
  have last : ∀ ρ : Nat → BitVec 64, LitsTrue ρ l → LitTrue ρ cc.val (decide (ch.val = 0)) := fun ρ h =>
    h (cc, decide (ch.val = 0)) (by rw [hlv]; simp)
  have mem1 : ∀ E : WEnv, CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin (ay, sy, cy, ey, true) psT E →
      ∃ m, E.memAt st1.epoch.val = some m ∧
        ∀ a w, E.view.stable a = some w → BeamcProofs.Sim.Memory.words m a = some w := fun E hE => by
    obtain ⟨m, hm, hw⟩ := hE.2.view
    refine ⟨m, ?_, hw⟩
    rw [hE.2.epoch] at hm
    rw [hep1]
    exact hm
  have nf2 : NodeFacts ar st vn := by
    obtain ⟨-, -, -, -, E, ρ, φ, hc, -, cv, lt, -, -, -, -, -, evn, -, hE⟩ := id co
    obtain ⟨m, hm, hw⟩ := mem1 E hE
    have pv : PathVal (wArena ar1) E ρ := by rw [← ea]; exact hc.pv
    have r := nodeFacts_branch hbf (by rw [← ea]; exact fa.1) pv (last ρ lt) hm hw
      (fun e he hv => cv e.1.val (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩)))) ar ⟨List.prefix_refl _, id⟩ hc.noOvf hc.small
        fa.1 _ .refl (by rw [ea]; exact hv))
      (by rw [evn]; exact nf.keep kept1 ss.1.1.1)
    rw [evn] at r
    exact r
  have pend : ∀ x, Pend { psT with lits := l, lit_at := v } x ↔ Pend psT x := fun x => Iff.rfl
  -- no state node or literal reaches a pending result
  have pf : PendFree { psT with lits := l, lit_at := v } l (ar, st) := by
    obtain ⟨cv1, rc⟩ := BeamcProofs.CertCheck.LiveWalk.cov_subst (Reads.ofState σt.m)
      (L := fun i => ¬ Pend psT i) (fun _ => hco.1) hs hfr.1
    have rl := BeamcProofs.CertCheck.LiveWalk.rl_of_subst rc mt ss.1.1.1
    refine ⟨BeamcProofs.CertCheck.LiveWalk.cov_branchFacts hbf cv1 rl, fun p hp => ?_,
      fun q hq => (hfr.2.2 q hq).mono (by rw [ea]; exact ss.1.1)⟩
    rw [hlv] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (hfr.2.1 p hp).mono (by rw [ea]; exact ss.1.1)
    · rw [List.mem_singleton] at hp; subst hp; rw [ea]; exact rl
  have al' : BeamcProofs.CertCheck.Walk.AliveIn ar { psT with lits := l, lit_at := v } st.epoch := by
    rw [hep]
    intro alv ha x hx
    exact hal.mono pre alv ((BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).trans ha) x hx
  -- the new terms are pinned to their words in this valuation
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, cmpi, ecm, ema, evn, pn, h⟩ := co
  have more := termPins_le (st := sy) (st' := st) pn
  have pins : BeamcProofs.CertCheck.Walk.Pinned (termPins npin sy st ρ) ar.nodes.val.length ρ :=
    termPins_pinned pn rb.2.1
  have hco' : BeamcProofs.CertCheck.Walk.CohAtP
      (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn (termPins npin sy st ρ)
        (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) { psT with lits := l, lit_at := v })
      Zn (Reads.ofState (seen X W ci σt'
        (ar, st, cur, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0)
      vn (termPins npin sy st ρ) l (ar, st) := by
    rw [hop.reads]
    refine BeamcProofs.CertCheck.Walk.CohAtP.viewMono hop.view
      ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, cmpi, ecm, ema, evn, pins, h.1, ?_⟩
    simp only
    rw [hep]
    obtain ⟨m, hm, hw⟩ := mem1 E h
    have pv : PathVal (wArena ar1) E ρ := by rw [← ea]; exact hc.pv
    have nt : NewTerms ar1 st1 st E ρ := by
      have r := factsV.2 E ρ pv (last ρ lt) h (by rw [← ea]; exact pn) evn (by rw [← ea]; exact cv)
      unfold NewTerms at r ⊢
      rw [hterms]
      exact r
    have vf := viewFacts_branch hbf pv (last ρ lt) hm hw pn
      (h.2.known.1.keep ss.1.1.1 (by exact hterms) (fun _ => rfl) kept1) nt
    have same : termPins npin st1 st ρ = termPins npin sy st ρ := by
      funext n
      unfold termPins
      rw [hterms]
    rw [same] at vf
    refine epochEnv_known (h.2.mono fun u hu => ?_) ⟨vf, h.2.known.2⟩
    obtain ⟨⟨alv, ha, x, hx, rfl⟩, hvn, hnp⟩ := hu
    exact BeamcProofs.CertCheck.Walk.AliveVal.back hal pre
      ⟨⟨alv, (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).trans ha, x, hx, rfl⟩, hvn, hnp⟩
  refine ⟨Zn, vn, termPins npin sy st ρ, hco', hop.zones Zn hzi, ⟨hpx.trans hop.ctxAddr.symm, vnl, sm, nf2,
    (mvi.pins more).keep pre
      (by rw [est]; exact congrArg (·.val) (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).2.1) hep (fun _ => rfl)
      hop.view,
    ⟨fun alv ha z hz => by
      obtain ⟨b, hb⟩ := hcp.1 alv (by rw [← hep]; exact (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).trans ha) z hz
      exact ⟨b, more _ _ hb⟩,
     fun hpos hne => by
      obtain ⟨b, hb⟩ := hcp.2
        (by rw [est] at hpos; rwa [← (BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step ss.1).2.1])
        (by rw [est] at hne; rwa [← (BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step ss.1).1])
      exact ⟨b, more _ _ (by rw [est]; rwa [(BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step ss.1).1])⟩⟩⟩, hpp.keep pre fun x hx nF => by
        rcases hpp x hx with ⟨j, hj⟩ | ⟨k, w, -, -, hw⟩
        · exact absurd hj (nF j)
        · exact (more _ _ hw).trans hw.symm,
    ⟨pf, al'⟩, ?_, ?_, hop.tgt⟩
  · simp only
    rw [hep]
    refine srcPart_event hsrc (fun _ _ _ _ _ r v _ _ ⟨e, alv, he, ha, hr⟩ =>
      ⟨⟨e, alv, he, (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).trans ha, hr⟩, fun h => ?_⟩)
      rfl rfl (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (fun arS psS Es hety hlit hnames hvl hdead heps arS0 psS0 wS0 hs hsrcS hsmf =>
        smf arS psS Es vn hety hlit hnames hvl hdead heps arS0 psS0 wS0 hs hsrcS rb.2.1 ⟨Zn, termPins npin sy st ρ, hco', al'⟩ hsmf)
    obtain ⟨w, hw, hrep⟩ := h
    exact ⟨w, more _ _ hw, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono hop.view hrep⟩
  · simp only
    rw [hep]
    refine srcPart_event hsrc (fun _ _ _ _ _ r v _ _ ha => ⟨ha, fun h => ?_⟩)
      rfl rfl (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    obtain ⟨w, hw, hrep⟩ := h
    exact ⟨w, more _ _ hw, BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono hop.view hrep⟩

/-- **`Ok` at a branch**: every recorded literal precedes the next barrier (whose epoch is at most
the current one `ep`), or if no barrier remains, has epoch at most `ep`. -/
theorem ok_of_branch {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {a : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q : certcheck_mach.path_check.P} {ep : Std.U32}
    (hle : ∀ bar, q.bars.val[q.next_bar.val]? = some bar → bar.epoch.val ≤ ep.val)
    (h : BeamcProofs.RouteB.Cut.Word.OkBelow S f V a q ep.val)
    (cur : BeamcProofs.RouteB.Cut.Word.EpochOk S f V a q ep)
    (hno_bar : q.bars.val.length ≤ q.next_bar.val →
      ∀ step0 lit0 pol0 ep0,
        certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep0)) →
        ep0.val ≤ ep.val) :
    BeamcProofs.RouteB.Cut.Word.Ok S f V a q := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun step0 lit0 pol0 ep0 e bn => ?_⟩
  have le : ep0.val ≤ ep.val := by
    unfold certcheck_mach.path_check.before_next_bar at bn
    dsimp only at bn
    split at bn
    · rename_i hge
      exact hno_bar hge step0 lit0 pol0 ep0 e
    · rename_i hlt
      rw [BeamcProofs.Ssa.bind_eq_ok] at bn; obtain ⟨b, hbi, bn⟩ := bn
      obtain ⟨hblt, hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbi
      have hbl := hle b (by rw [List.getElem?_eq_getElem hblt, hb_eq])
      have hbep : ep0.val ≤ b.epoch.val := by
        simpa using Result.ok_injective bn
      omega
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact h.2.2.2.2 step0 lit0 pol0 ep0 e lt
  · obtain rfl : ep0 = ep := UScalar.eq_of_val_eq eq
    exact cur

end BeamcProofs.CertCheck.CutWalk
