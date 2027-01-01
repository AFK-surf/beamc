import BeamcProofs.RouteB.Checker.CutPathsOf
import BeamcProofs.CertCheck.SegprodBranch
import BeamcProofs.RouteB.Checker.MachStepEffect
import BeamcProofs.CertCheck.SegprodAbsorbStep
import BeamcProofs.CertCheck.BarStepOnce

/-!
# The listed path on the machine's arm (P4, `HopSel`: `StepHop`'s choice of `p`)

`StepHop` picks a listed path `p` extending the index `(c, π, i)` whose arm at `i` is the machine's
(`OnArm`). The listed paths are the certificate's (`PathsOf`), and rule 4 (`CutGood`) lists every
sibling arm, so both arms of a branch are there:

* `run_sibling`: a run whose arms are `a1` up to a branch's and then `b` visits the same steps up to
  that branch and takes `b` there;
* `select_arm`: from a listed path extending `(c, π, i)`, a listed path extending it whose choice at a
  branch step `s` is `bit s`, for any `bit`;
* `tgtAt_arm`: at a branch the walk's cursor reads the arm the trace records;
* `onArm_select`: with `bit` the machine's condition (not where the machine lands: a jump to the
  next op lands at the same place either way, V2), the path is on the machine's arm (`branch_evalC`,
  `step_fails_none`).
* `jcc_cond_defined`: the condition is defined where the machine runs the branch's `Jcc`, over the
  absorbed ops before it (they keep the flags).

Named premises of `onArm_select`: `def_` (the condition is defined at the branch: `jcc_cond_defined`
at a macro step, the boundary count `E` at an empty one, LV); `pre` (the producer's arena is a prefix
of the walk's); `sf` (`SegFwd`, `segFwd_of_check_segment`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CutArmSel

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.ArmsReach
open BeamcProofs.CertCheck.CutShape (choiceAt run_prefix_det)
open BeamcProofs.CertCheck.TgtCover (PathOfCut CutGood)
open BeamcProofs.RouteB.Checker.CutPathsOf

/-- **A sibling run**: at a branch the run `(a1, t1)` visits at position `i`, some arm `e` of `a1` is
the choice there, and every run whose arms start with `a1`'s before `e` and then `b` has the same trace
before `i` and is at the same step at `i` with the choice `b`. -/
theorem run_sibling {s : opt_verify.seg.Segment} {st : Nat} {a1 : List Std.U32}
    {t1 : List (Nat × Nat)} (r1 : ArmRun s st a1 t1) :
    ∀ (i : Nat) (u : Nat × Nat) (stp : opt_verify.seg.SymStep) (cd th el : Std.U32),
      t1[i]? = some u → s.steps.val[u.1]? = some stp → stp.kind = .Branch cd th el →
      ∃ (e : Nat) (he : e < a1.length), (a1[e]).val = u.2 ∧
        ∀ (b : Std.U32) (a2 : List Std.U32) (t2 : List (Nat × Nat)), a1.take e ++ [b] <+: a2 →
          ArmRun s st a2 t2 → (∀ j, j < i → t2[j]? = t1[j]?) ∧ t2[i]? = some (u.1, b.val) := by
  induction r1 with
  | @stop st stp0 hs hk =>
    intro i u stp cd th el hu hsu hku
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rw [hs] at hsu; cases hsu; rw [hk] at hku; cases hku
    | succ k => simp at hu
  | @fail st stp0 hs hk hf =>
    intro i u stp cd th el hu hsu hku
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rw [hs] at hsu; cases hsu; rw [hk] at hku; cases hku
    | succ k => simp at hu
  | @pass st stp0 rest tr hs hk hf r ih =>
    intro i u stp cd th el hu hsu hku
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rw [hs] at hsu; cases hsu; rw [hk] at hku; cases hku
    | succ k =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨e, he, hv, h⟩ := ih k u stp cd th el hu hsu hku
      refine ⟨e + 1, by simp only [List.length_cons]; omega, by simpa using hv,
        fun b a2 t2 hp r2 => ?_⟩
      simp only [List.take_succ_cons, List.cons_append] at hp
      rcases inv_floatFail r2 hs hk hf with ⟨rfl, -⟩ | ⟨rest2, tr2, rfl, rfl, r2'⟩
      · exact absurd (List.cons_prefix_cons.mp hp).1 (by decide)
      · obtain ⟨h1, h2⟩ := h b rest2 tr2 (List.cons_prefix_cons.mp hp).2 r2'
        refine ⟨fun j hj => ?_, by simpa using h2⟩
        cases j with
        | zero => rfl
        | succ j => simpa using h1 j (by omega)
  | @float st stp0 rest tr hs hk hf r ih =>
    intro i u stp cd th el hu hsu hku
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rw [hs] at hsu; cases hsu; rw [hk] at hku; cases hku
    | succ k =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨e, he, hv, h⟩ := ih k u stp cd th el hu hsu hku
      refine ⟨e, he, hv, fun b a2 t2 hp r2 => ?_⟩
      obtain ⟨tr2, rfl, r2'⟩ := inv_floatPlain r2 hs hk hf
      obtain ⟨h1, h2⟩ := h b a2 tr2 hp r2'
      refine ⟨fun j hj => ?_, by simpa using h2⟩
      cases j with
      | zero => rfl
      | succ j => simpa using h1 j (by omega)
  | @branch st stp0 c0 th0 el0 a rest tr hs hk ha r ih =>
    intro i u stp cd th el hu hsu hku
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      refine ⟨0, by simp, by simp, fun b a2 t2 hp r2 => ⟨fun j hj => by omega, ?_⟩⟩
      obtain ⟨a', rest', tr', rfl, -, rfl, -⟩ := inv_branch r2 hs hk
      simp only [List.take_zero, List.nil_append] at hp
      obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hp
      simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨e, he, hv, h⟩ := ih k u stp cd th el hu hsu hku
      refine ⟨e + 1, by simp only [List.length_cons]; omega, by simpa using hv,
        fun b a2 t2 hp r2 => ?_⟩
      simp only [List.take_succ_cons, List.cons_append] at hp
      obtain ⟨a', rest', tr', rfl, -, rfl, r2'⟩ := inv_branch r2 hs hk
      obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
      obtain ⟨h1, h2⟩ := h b rest' tr' hp' r2'
      refine ⟨fun j hj => ?_, by simpa using h2⟩
      cases j with
      | zero => rfl
      | succ j => simpa using h1 j (by omega)
  | @plain st stp0 rest tr hs hk r ih =>
    intro i u stp cd th el hu hsu hku
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      rw [hs] at hsu; cases hsu; rw [hku] at hk; exact hk.elim
    | succ k =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨e, he, hv, h⟩ := ih k u stp cd th el hu hsu hku
      refine ⟨e, he, hv, fun b a2 t2 hp r2 => ?_⟩
      obtain ⟨tr2, rfl, r2'⟩ := inv_plain r2 hs hk
      obtain ⟨h1, h2⟩ := h b a2 tr2 hp r2'
      refine ⟨fun j hj => ?_, by simpa using h2⟩
      cases j with
      | zero => rfl
      | succ j => simpa using h1 j (by omega)

variable {World : Type}

/-- **A listed path with the wanted arm**: from a listed path extending `(c, π, i)`, a listed path `q`
extending it such that every run of cut `c`'s segment with `q`'s choices through `i`, if it is at a
branch step `s` at `i`, takes `bit s` there. -/
theorem select_arm {X : CutCtx World} {paths : List CPath} (hP : PathsOf X paths)
    (good : ∀ ci, ci < X.segs.val.length → CutGood X.segs X.cert.cut ci)
    {p : CPath} {c i : Nat} {π : Nat → Nat} (hp : p ∈ paths) (he : Extends p c π i)
    (bit : Nat → Nat) (hbit : ∀ s, bit s ≤ 1) :
    ∃ q ∈ paths, Extends q c π i ∧
      ∀ (hs : c < X.segs.val.length) (a : List Std.U32) (tr : List (Nat × Nat)),
        ArmRun X.segs.val[c] 0 a tr → (∀ j, j < i + 1 → choiceAt tr j = push π i (q.choice i) j) →
        ∀ (u : Nat × Nat) (stp : opt_verify.seg.SymStep) (cd th el : Std.U32), tr[i]? = some u →
          X.segs.val[c].steps.val[u.1]? = some stp → stp.kind = .Branch cd th el →
          u.2 = bit u.1 := by
  obtain ⟨x, ci, hx, hs, t1, po, r1, rfl⟩ := (hP p).mp hp
  obtain ⟨hc, hl, hch⟩ := he
  simp only [cpathOf] at hc hl hch
  subst hc
  -- any run with a listed trace's choices through `i` is at that trace's step at `i`
  have at_i : ∀ {t : List (Nat × Nat)} {a0 : List Std.U32}, ArmRun X.segs.val[ci] 0 a0 t →
      i < t.length → (∀ j, j < i → choiceAt t j = π j) →
      ∀ {a tr}, ArmRun X.segs.val[ci] 0 a tr →
        (∀ j, j < i + 1 → choiceAt tr j = push π i (choiceAt t i) j) →
        ∀ {u}, tr[i]? = some u → t[i]? = some u := by
    intro t a0 r0 hlt hpre a tr r hcs u hu
    obtain ⟨hi, hui⟩ := List.getElem?_eq_some_iff.mp hu
    have h := (run_prefix_det r r0 hi hlt (fun j hj => by
      rw [hcs j (by omega)]
      unfold push
      split
      · rename_i e; rw [e]
      · exact (hpre j (by omega)).symm)).1
    rw [List.getElem?_eq_getElem hlt, ← h, hui]
  obtain ⟨u0, hu0⟩ : ∃ u0, t1[i]? = some u0 := ⟨_, List.getElem?_eq_getElem hl⟩
  by_cases hbr : ∃ stp cd th el, X.segs.val[ci].steps.val[u0.1]? = some stp ∧
      stp.kind = .Branch cd th el ∧ u0.2 ≠ bit u0.1
  · -- the sibling path takes the other arm
    obtain ⟨stp, cd, th, el, hsu, hku, hne⟩ := hbr
    obtain ⟨e, hea, hv, sib⟩ := run_sibling r1 i u0 stp cd th el hu0 hsu hku
    obtain ⟨-, hall, -⟩ := good ci hs
    obtain ⟨_, _, -, hsib⟩ := hall x po
    obtain ⟨b, hb1, y, hy, poy, hpre⟩ := hsib e hea
    obtain ⟨_, _, ⟨t2, r2⟩, -⟩ := hall y poy
    obtain ⟨hsame, h2⟩ := sib b _ t2 hpre r2
    have hbv : b.val = bit u0.1 := by have := hbit u0.1; rw [hv] at hb1; omega
    have hlt2 : i < t2.length := (List.getElem?_eq_some_iff.mp h2).1
    have hpre2 : ∀ j, j < i → choiceAt t2 j = π j := fun j hj => by
      rw [← hch j hj]; unfold choiceAt; rw [hsame j hj]
    refine ⟨cpathOf X.f X.cert.cut X.segs.val[ci] (X.cert.cut.paths.val[y]) ci t2,
      (hP _).mpr ⟨y, ci, hy, hs, t2, poy, r2, rfl⟩, ⟨rfl, hlt2, hpre2⟩, ?_⟩
    intro _ a tr r hcs u stp' cd' th' el' hu _ _
    have h := at_i r2 hlt2 hpre2 r hcs hu
    rw [h2] at h
    cases h
    exact hbv
  · -- the path itself does
    refine ⟨_, hp, ⟨rfl, hl, hch⟩, ?_⟩
    intro _ a tr r hcs u stp cd th el hu hsu hku
    have h := at_i r1 hl hch r hcs hu
    rw [hu0] at h
    cases h
    by_contra hne
    exact hbr ⟨stp, cd, th, el, hsu, hku, hne⟩

/-- **At a branch the walk's cursor reads the arm the trace records**: a running walk state at index
`i` whose cursor is at a branch step is at the trace's step `i`, and the arm it reads next is the
trace's choice there. -/
theorem tgtAt_arm {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {tr : List (Nat × Nat)}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hT : PathTrace X pi ci tr) (hr : y.2.2.2.2 = true)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
    (sf : BarStepOnce.SegFwd X.segs.val[ci.val])
    {stp : opt_verify.seg.SymStep} {cd th el : Std.U32}
    (hstp : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp)
    (hk : stp.kind = .Branch cd th el) {ch : Std.U32}
    (hch : (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms).val[y.2.2.1.choice.val]? = some ch) :
    tr[i]? = some (y.2.2.1.step.val, ch.val) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _bar_cont, _smf_allow, _hsr, _hal, _hpr, _htr, _hsm, _hbf, _hbc, _hsmf, hw⟩ := ht
  obtain ⟨_, _, run⟩ := hT
  have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa [BeamcProofs.Ssa.deref_val] using run
  rcases (CutEndLabel.runInv_walk hw rfl c0).1 hr with hcur | hnone
  · unfold CurRun at hcur
    obtain ⟨a, rest, tr', hda, -, hdt, -⟩ := inv_branch hcur hstp hk
    obtain ⟨hlt, hav, -⟩ := drop_head hda
    rw [List.getElem?_eq_getElem hlt, hav] at hch
    cases hch
    have h := congrArg (fun l => l[0]?) hdt
    simpa [List.getElem?_drop] using h
  · -- past the segment: no branch step at `NONE` (its arms are later steps)
    exfalso
    have h := ((sf _ _ hstp).2 cd th el hk).1
    have := BarStepOnce.u32_le_none th
    rw [hnone] at h
    omega

/-- **The listed path on the machine's arm** (`StepHop`'s `p`): among the listed paths extending
`(c, π, i)` one takes, at `i`, the arm of the machine's condition at `σt`. -/
theorem onArm_select {X : CutCtx World} {W : SegCalls} {paths : List CPath}
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {σt : BeamcProofs.Sim.MachEv.State World}
    (hP : PathsOf X paths)
    (good : ∀ ci, ci < X.segs.val.length → CutGood X.segs X.cert.cut ci)
    (sf : ∀ (ci : Std.Usize) (hs : ci.val < X.segs.val.length), BarStepOnce.SegFwd X.segs.val[ci.val])
    (I : ∀ (ci : Std.Usize) (hs : ci.val < X.segs.val.length),
      SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (no : W.arF.overflow = false) {p : CPath} {c i : Nat} {π : Nat → Nat} (hp : p ∈ paths)
    (he : Extends p c π i)
    (pre : ∀ pi ci ar0 w0 y psT lits, Accepted X pi ci ar0 w0 → TgtAt X pi ci ar0 w0 i y psT lits →
      W.arF.nodes.val <+: y.1.nodes.val)
    (def_ : ∀ pi ci ar0 w0 tr, InvPath X c π i pi ci ar0 w0 tr → ∀ (hs : ci.val < X.segs.val.length),
      ∀ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
      ∀ stp cd th el, X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp →
        stp.kind = .Branch cd th el →
      ∀ (cl : SegprodTrace.Call W.mf W.sigs W.atoms) cond l, W.C ci y.2.2.1.step.val = some cl →
        cl.op = .Jcc cond l → ∃ b, σt.m.condition cond = some b) :
    ∃ q ∈ paths, Extends q c π i ∧ OnArm X entryCsr pin c π i q σt := by
  classical
  -- the arm the machine's condition selects at step `s`
  let bit : Nat → Nat := fun s =>
    if ∃ (ci : Std.Usize) (cl : SegprodTrace.Call W.mf W.sigs W.atoms) (cond : beamc_core.mach.Cond)
        (l : Std.U32), ci.val = c ∧ W.C ci s = some cl ∧ cl.op = .Jcc cond l ∧
          σt.m.condition cond = some true then 0 else 1
  obtain ⟨q, hq, heq, sel⟩ := select_arm hP good hp he bit
    (fun s => by simp only [bit]; split <;> omega)
  refine ⟨q, hq, heq, ?_⟩
  intro pi ci ar0 w0 tr hrun hpc hs y psT lits ht hr
  -- `armTaken_of`, with the condition asked at a branch step only: a stub's `Jcc` also pushes a
  -- `Float` / `Gc`, whose choice says nothing of the condition
  intro stp ch hstp hch Zn E ρ φ _ _
  refine ⟨fun cd th el hk => ?_, fun _ hf => ?_⟩
  swap
  · have e : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
      simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]
    exact absurd ((SegprodTrace.step_fails_none (I ci hs) hstp).trans e) hf
  obtain ⟨cl, cond, l, hC, hop, hw⟩ := SegprodTrace.branch_evalC (I ci hs) no hstp hk
    (pre pi ci ar0 w0 y psT lits hrun.2.1 ht)
  obtain ⟨hci, hacc, hT, hlt, hcs⟩ := hrun
  have hu := tgtAt_arm ht hT hr hpc hs (sf _ hs) hstp hk hch
  obtain ⟨b, hb⟩ := def_ pi ci ar0 w0 tr ⟨hci, hacc, hT, by omega, fun j hj => by
    rw [hcs j (by omega)]; unfold push; rw [if_neg (by omega)]⟩ hs y psT lits ht hr stp cd th el hstp
    hk cl cond l hC hop
  obtain ⟨_, _, run⟩ := hT
  subst hci
  have hv : ch.val = bit y.2.2.1.step.val := sel hs _ tr run hcs _ stp cd th el hu hstp hk
  rw [hw E ρ σt.m, hb, hv]
  cases b with
  | true =>
    have h0 : bit y.2.2.1.step.val = 0 := if_pos ⟨ci, cl, cond, l, rfl, hC, hop, hb⟩
    rw [h0]; rfl
  | false =>
    have h1 : bit y.2.2.1.step.val = 1 := if_neg (by
      rintro ⟨ci', cl', cond', l', hci', hC', hop', hb'⟩
      obtain rfl : ci' = ci := UScalar.eq_of_val_eq hci'
      rw [hC] at hC'
      cases hC'
      rw [hop] at hop'
      cases hop'
      rw [hb] at hb'
      cases hb')
    rw [h1]; rfl

section Cond

variable {arch : BeamcProofs.Sim.MachEv.Arch} {mabi : BeamcProofs.Sim.MachEv.Abi}
  {prog : BeamcProofs.Sim.MachEv.Prog} {tbl : BeamcProofs.Sim.MachEv.AbiTable World}
  {runtime : BeamcProofs.Spec.Runtime World}

/-- **The machine at a `Jcc` it steps from has the condition defined**, read at any state that differs
from it only in the pc (the start of the macro step: the absorbed ops keep the flags,
`absorb_run`). -/
theorem jcc_cond_defined {σ σ' : BeamcProofs.Sim.MachEv.State World} {k : Nat}
    {tr : BeamcProofs.Spec.Trace} {cond : beamc_core.mach.Cond} {l : Std.U32}
    (hop : prog.opAt σ.func k = some (.Jcc cond l))
    (step : BeamcProofs.Sim.MachEvStep arch mabi prog tbl runtime
      { σ with m := σ.m.goto k } tr σ') :
    ∃ b, σ.m.condition cond = some b := by
  have hc : ∀ cd, (σ.m.goto k).condition cd = σ.m.condition cd := fun cd => by
    cases cd <;> rfl
  cases step with
  | localOp _ hops h _ =>
    have hat := hop
    simp only [BeamcProofs.Sim.MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hat
    rcases BeamcProofs.RouteB.Checker.MachStepEffect.jcc_post hat h with ⟨hb, -⟩ | ⟨hb, -⟩
    · exact ⟨true, by rw [← hc]; exact hb⟩
    · exact ⟨false, by rw [← hc]; exact hb⟩
  | rtCall _ hc' =>
    exfalso
    unfold BeamcProofs.Sim.MachEv.AbiTable.calleeAt at hc'
    have hop' : prog.opAt σ.func (σ.m.goto k).pc = some (.Jcc cond l) := hop
    rw [hop'] at hc'
    cases hc'
  | _ => simp_all [BeamcProofs.Sim.MState.goto]

end Cond

end BeamcProofs.RouteB.Checker.CutArmSel
