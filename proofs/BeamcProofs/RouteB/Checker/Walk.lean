import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.Collect
import BeamcProofs.CertCheck.WalkGc
import BeamcProofs.CertCheck.WalkGcStep

/-!
# The target walk keeps `Coh` (rule 5 closure, `walk_coh`) — `walk_coh`

Shape agreed with P1 (12-14 20:54, 23:40) and LV (consumer, `CutCompose.lean` #1663). The walk's
loop state after `j` iterations of `next_event_loop` on one path is `xs j`; `R j` the machine reads
before target step `j` (index `j` = the `ArmRun` trace's `tr[j]`, the choice `CutShape.choiceAt`).

Per iteration, by the kind of the step at the cursor:
* `Stutter` / `Join` / `Float` (no failure): a machine step, its `StepEffect` given for **every**
  coherent environment (`eff`; E2's `segprod_sound`, L1 / LV) — `CertCheck.Walk.cohAt_write`;
* `Float` with a failure predicate, `Branch`: a substitution (`cohAt_subst`), a branch's new facts
  true (`branch`, **`BRANCH-FACTS`**) — `cohAt_branch`;
* `Barrier`: the arguments' substitutions (`cohAt_resolveAll`), then P1's rule 6 (`bar`);
* `Gc`: `CertCheck.WalkGcStep.cohAtP_applyGc_pin` from `apply_gc`'s acceptance, given the machine
  half of the collection at its states (`gc`: `GcPremPin`: `GcMachPin`, the heap region, 8-byte slots);
* `End`: the operands' substitutions (`cohAt_resolveAll`).
Every intermediate arena satisfies `Facts` and every state `InArena` (**`STATE-IN-ARENA`**).

The proof is the induction over `iter` with `cohAt_iter` (`CertCheck.Walk.cohAt_step`).
`LitsTrue ρ ps.lits` is a separate conjunct proved alongside (`litsTrue_extend` /
`litsTrue_collect`, P1 00:19), not part of `Coh`.
-/

namespace BeamcProofs.RouteB.Checker.Walk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.EvalStable (MachTree)
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}

variable {lits : certcheck_word.Lits}

/-- The target walk's loop state (`next_event_loop`'s tuple). -/
abbrev WState := Arena × MState × certcheck_mach.Cursor × certcheck_mach.Ev × Bool

/-- One iteration of the target walk that continues. -/
def Iter (s : opt_verify.seg.Segment) (choices : Slice U32) (x x' : WState) : Prop :=
  certcheck_mach.next_event_loop.body s choices x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 =
    ok (ControlFlow.cont x')

/-- The segment step at the cursor. -/
def stepAt (s : opt_verify.seg.Segment) (x : WState) : Option opt_verify.seg.SymStep :=
  s.steps.val[x.2.2.1.step.val]?

/-- The checker's `MState` part of a walk state as `CohAt`'s pair. -/
abbrev pair (x : WState) : Arena × MState := (x.1, x.2.1)

/-- **What one iteration needs** (`CertCheck.Walk.cohAtP_step`'s premises, with the reads before
and after the target step). `P` is what the walk's environment satisfies (`WalkEnv`): `eff`,
`branch` and `gc` are asked only there. At the default `P := True`, `eff` cannot hold at a step that writes a
word `Coh` leaves free (EFF-ENV-FIXED, `BifCmpEffEnv.eff_literal_false`): a discharge must use
`WalkEnv`. -/
structure StepPrem (Zn Zn' : BeamcProofs.CertCheck.Region.Zones) (R R' : Reads)
    (hv hv' : BeamcProofs.Sim.HeapView) (ma : Nat → Option BeamcProofs.Sim.Memory) (pin pin' : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (lits : certcheck_word.Lits) (s : opt_verify.seg.Segment)
    (x x' : WState)
    (stp : opt_verify.seg.SymStep) (P : WEnv → Prop := fun _ => True) : Prop where
  hstp : s.steps.val[x.2.2.1.step.val]? = some stp
  /-- **`STATE-IN-ARENA`** after the step. -/
  sia : InArena (pair x')
  /-- An accepted path has no `Bad` event. -/
  nobad : x'.2.2.2.2 = false → ∀ k, x'.2.2.2.1 ≠ certcheck_mach.Ev.Bad k
  /-- A write step's machine effect (E2's `segprod_sound`), for every coherent environment that
  satisfies `P`. Asked of the write kinds only: at a `Gc` step it would forbid the collection to
  move a register (B 12-22), and at a barrier the call has not run yet. -/
  eff : (stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float) →
    ∀ {Zn} A S, ((A, S) = (x.1, x.2.1) ∨
      ∃ cond c, certcheck_mach.subst x.1 x.2.1 cond = ok (c, A, S)) →
    ∀ E ρ φ, Coh Zn R A S E ρ φ → P E →
    StepEffect (wArena A) E R R' (alloc.vec.Vec.deref stp.writes).val
  /-- The step's writes are well formed (`check_segment`); a term comparison among them also needs
  the path's prophecy at the step (`cohAtP_iter`'s `cmp`, `CMPMEM-PROPHECY`). -/
  swf : SegWF (wArena x.1) (alloc.vec.Vec.deref stp.writes)
  /-- A step that neither writes nor collects keeps the reads (a collection's are `gc`'s). -/
  keep : (stp.kind ≠ .Stutter ∧ stp.kind ≠ .Join ∧ stp.kind ≠ .Float ∧
      ∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → R' = R
  /-- A taken failure keeps the reads. -/
  failR : ∀ p, x'.2.2.2.1 = certcheck_mach.Ev.Fails x.2.2.1.step p true → R' = R
  /-- **`BRANCH-FACTS`**: a branch's new tag / size facts are true, at the state the branch's
  condition substitution leaves (STEP-BRANCH-SAT: stated at that arena and state only, not for
  every arena, where it would be refutable), and where the walk is: `P`, the pins, the value map
  `vn`, the slot memories, the cover, the literals and the view (EFF-ENV-FIXED (d)). -/
  branch : ∀ cond th el, stp.kind = .Branch cond th el → ∀ c ar1 st1,
    certcheck_mach.subst x.1 x.2.1 cond = ok (c, ar1, st1) →
    ∀ E ρ φ, Coh Zn R ar1 st1 E ρ φ → P E → Pinned pin ar1.nodes.val.length ρ → E.valNode = vn →
      E.memAt = ma → BeamcProofs.CertCheck.Extend.OpqFree E →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 → LitsTrue ρ lits →
      BeamcProofs.CertCheck.LiveWalk.LitsRL E.live ar1 lits → E.view.Le hv →
      BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ x'.2.1
  /-- Not the `B_BIFCMP` boundary: that step stops the walk (`Ev::Gc`), so it is an event, and
  `BifCmpWalk.cohAtP_bifcmp` / `BifCmpEff.cohAtP_bifcmp_producer` keep `CohAtP` across it. -/
  notBif : ∀ imm args ro, stp.kind ≠ .Barrier mach_verify.segprod.B_BIFCMP imm args ro
  /-- The zones stay outside a collection (a collection's are the machine's after it, `GcMachPin`). -/
  zn : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → Zn' = Zn
  /-- **VIEW-PIN** outside a collection: the machine's heap view only grows (no write meets it:
  STORE-REGION, owner RC; the heap register only rises). -/
  vle : (∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) → hv.Le hv'
  /-- A collection: the machine half at the collection's states (`WalkGcStep.GcPremPin`:
  the walk's pins before it, its value map and `P`). At `P := True` it asks
  about environments the walk never has: a discharge must use `WalkEnv`. Before and after are one
  `P`: with entry CSR words fixed in it, no collection that moves a caller's register root meets it;
  the entry words per epoch are LV's half of CSR-PHYSREG-ROOT. -/
  gc : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm →
    BeamcProofs.CertCheck.WalkGcStep.GcPremPin Zn Zn' R R' hv hv' ma pin vn lits x.1 x.2.1
      (alloc.vec.Vec.deref ro) (alloc.vec.Vec.deref ke) rm (k != ssa_sym.sym.NONE) x'.1 x'.2.1 P P
  /-- **`TERMCMP-OPERAND-WORDS`**: every pin after the step is an old pin kept by a step without a
  collection, or a word every coherent valuation after the step has (`Walk.Forced`). -/
  pins : ∀ x w, pin' x = some w →
    ((∀ k ro ke rm, stp.kind ≠ .Gc k ro ke rm) ∧ pin x = some w) ∨ Forced Zn' R' (pair x') x w
  /-- A branch's condition is a machine tree (`check_segment`'s `mach_tree_ok`). -/
  bmt : ∀ cond th el, stp.kind = .Branch cond th el → MachTree (wArena x.1) cond.val
  /-- **`NO-NEW-VALUE`**: a target step appends no value node (R3's fail-closed `no_value_since`
  after each target step, P1 12-15 18:07): the value layer's meanings are the global `V`, never
  chosen by the walk (`Extend.Ex`). -/
  nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena x.1) (wArena x'.1)
  /-- **`MovedRec.UpTo` at a collection**: no entry in `moved` names a future epoch (for B2
  `carry_known_moved`, so every entry matched at `epoch + 1` is a fresh `record_moved` entry). -/
  hMv : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm → ∀ m ∈ x.2.1.moved.val, m.1.val ≤ x.2.1.epoch.val

/-- An iteration that continues was running. -/
theorem iter_running {s : opt_verify.seg.Segment} {choices : Slice U32} {x x' : WState}
    (h : Iter s choices x x') : x.2.2.2.2 = true := by
  cases hr : x.2.2.2.2
  · unfold Iter at h
    rw [hr] at h
    unfold certcheck_mach.next_event_loop.body at h
    simp at h
  · rfl

/-- **One iteration keeps `CohAtP P`** for a `FrameStable` `P` (LV's `Obligations.step`). -/
theorem cohAtP_iter {P : WEnv → Prop} (hP : FrameStable P) {R R' : Reads} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x x' : WState} {stp : opt_verify.seg.SymStep} (h : Iter s choices x x')
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    {pin' : Nat → Option (BitVec 64)}
    (p : StepPrem Zn Zn' R R' hv hv' ma pin pin' vn lits s x x' stp P) (fa : Facts x'.1)
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena x.1) (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm R x.2.1)
    (c : CohAtP P Zn R hv cm ma vn pin lits (pair x)) :
    CohAtP P Zn' R' hv' cm ma vn pin' lits (pair x') := by
  obtain ⟨ar, st, cur, ev, run⟩ := x
  obtain ⟨ar', st', cur', ev', run'⟩ := x'
  have hr : run = true := iter_running h
  subst hr
  exact cohAtP_step hP R R' s choices stp h p.hstp c fa p.sia p.nnv p.nobad p.eff p.swf cmp
    (fun k => p.keep ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩) p.failR
    p.branch (fun k ro ke rm hk => CohAtP.repin (BeamcProofs.CertCheck.WalkGcStep.cohAtP_applyGc_pin hP hP R R'
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h p.hstp p.nobad hk) c fa p.nnv
      p.sia
      (p.gc k ro ke rm hk) (p.hMv k ro ke rm hk)) (fun y w hy => by
        rcases p.pins y w hy with ⟨ngc, -⟩ | hf
        · exact absurd hk (ngc k ro ke rm)
        · exact .inr hf))
    (fun imm args ro hk => absurd hk (p.notBif imm args ro)) p.zn p.vle
    (fun ngc y w hy => by
      rcases p.pins y w hy with ⟨-, ho⟩ | hf
      · exact .inl ho
      · exact .inr hf) p.bmt

/-- `cohAtP_iter` at `True`. -/
theorem cohAt_iter {R R' : Reads} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x x' : WState} {stp : opt_verify.seg.SymStep} (h : Iter s choices x x')
    {Zn' : BeamcProofs.CertCheck.Region.Zones} {hv' : BeamcProofs.Sim.HeapView}
    {pin' : Nat → Option (BitVec 64)}
    (p : StepPrem Zn Zn' R R' hv hv' ma pin pin' vn lits s x x' stp) (fa : Facts x'.1)
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena x.1) (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm R x.2.1)
    (c : CohAt Zn R hv cm ma vn pin lits (pair x)) : CohAt Zn' R' hv' cm ma vn pin' lits (pair x') :=
  (cohAtP_iter frameStable_true h p fa cmp c.toP).toCohAt

/-- One iteration only grows the arena. -/
theorem grow_iter {R R' : Reads} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x x' : WState} {stp : opt_verify.seg.SymStep} (h : Iter s choices x x')
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {hv hv' : BeamcProofs.Sim.HeapView}
    {pin pin' : Nat → Option (BitVec 64)}
    {P : WEnv → Prop}
    (p : StepPrem Zn Zn' R R' hv hv' ma pin pin' vn lits s x x' stp P) (ba : Below (pair x)) :
    Grow (pair x) (pair x') := by
  obtain ⟨ar, st, cur, ev, run⟩ := x
  obtain ⟨ar', st', cur', ev', run'⟩ := x'
  have hr : run = true := iter_running h
  subst hr
  exact iter_grows R s choices stp h p.hstp ba p.nobad (fun k ro ke rm hk =>
    BeamcProofs.CertCheck.WalkGcStep.applyGc_grow R
      (BeamcProofs.CertCheck.WalkGcStep.iter_applyGc s choices stp h p.hstp p.nobad hk))

/-- **`walkP_coh`** (`walk_coh` for a `FrameStable` predicate `Q` on the environment, `WalkEnv`): the
target walk keeps a coherent valuation along an accepted path's steps,
given the facts of the path's final arena (from acceptance: no overflow, `intern`'s checks). It covers
the steps between two events only: a `B_BIFCMP` step stops the walk (`Ev::Gc`) and has no `StepPrem`
(`notBif`); `BifCmpWalk.cohAtP_bifcmp` crosses it. -/
theorem walkP_coh {Q : WEnv → Prop} (hQ : FrameStable Q) (s : opt_verify.seg.Segment) (choices : Slice U32) (xs : Nat → WState)
    (Zn : Nat → BeamcProofs.CertCheck.Region.Zones) (R : Nat → Reads)
    (H : Nat → BeamcProofs.Sim.HeapView) (P : Nat → Nat → Option (BitVec 64))
    (lits : certcheck_word.Lits)
    (i : Nat)
    (iter : ∀ j < i, Iter s choices (xs j) (xs (j + 1)))
    (prem : ∀ j < i, ∃ stp, StepPrem (Zn j) (Zn (j + 1)) (R j) (R (j + 1)) (H j) (H (j + 1)) ma (P j) (P (j + 1)) vn lits s
      (xs j) (xs (j + 1)) stp Q)
    (cmp : ∀ j < i, ∀ stp, s.steps.val[(xs j).2.2.1.step.val]? = some stp →
      BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena (xs j).1) (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (R j) (xs j).2.1)
    (faEnd : Facts (xs i).1)
    (start : CohAtP Q (Zn 0) (R 0) (H 0) cm ma vn (P 0) lits (pair (xs 0))) :
    CohAtP Q (Zn i) (R i) (H i) cm ma vn (P i) lits (pair (xs i)) := by
  -- every state's bookkeeping: the start's, then `STATE-IN-ARENA` after each step
  have bel : ∀ j ≤ i, Below (pair (xs j)) := by
    intro j hj
    cases j with
    | zero => exact start.1
    | succ j => obtain ⟨_, p⟩ := prem j (by omega); exact p.sia.1
  -- the arena only grows from any step to the end
  have grow : ∀ d j, j + d = i → Grow (pair (xs j)) (pair (xs i)) := by
    intro d
    induction d with
    | zero => intro j hj; subst hj; exact ⟨List.prefix_refl _, id⟩
    | succ d ih =>
      intro j hj
      obtain ⟨_, p⟩ := prem j (by omega)
      exact grow_trans (grow_iter (iter j (by omega)) p (bel j (by omega))) (ih (j + 1) (by omega))
  have fa : ∀ j ≤ i, Facts (xs j).1 := fun j hj => facts_back' (grow (i - j) j (by omega)) faEnd
  -- the coherent valuation, step by step
  have main : ∀ j ≤ i, CohAtP Q (Zn j) (R j) (H j) cm ma vn (P j) lits (pair (xs j)) := by
    intro j
    induction j with
    | zero => intro _; exact start
    | succ j ih =>
      intro hj
      obtain ⟨_, p⟩ := prem j (by omega)
      exact cohAtP_iter hQ (iter j (by omega)) p (fa (j + 1) hj) (cmp j (by omega) _ p.hstp) (ih (by omega))
  exact main i le_rfl

/-- **`walk_coh`** (`walkP_coh` at `True`; its `prem` cannot be met on a path with a step EFF-ENV-FIXED
refutes, and its `gc` must not be used: use `walkP_coh` at `WalkEnv`): the target walk keeps a coherent valuation along an accepted path's steps,
given the facts of the path's final arena (from acceptance: no overflow, `intern`'s checks). -/
theorem walk_coh (s : opt_verify.seg.Segment) (choices : Slice U32) (xs : Nat → WState)
    (Zn : Nat → BeamcProofs.CertCheck.Region.Zones) (R : Nat → Reads)
    (H : Nat → BeamcProofs.Sim.HeapView) (P : Nat → Nat → Option (BitVec 64))
    (lits : certcheck_word.Lits)
    (i : Nat)
    (iter : ∀ j < i, Iter s choices (xs j) (xs (j + 1)))
    (prem : ∀ j < i, ∃ stp, StepPrem (Zn j) (Zn (j + 1)) (R j) (R (j + 1)) (H j) (H (j + 1)) ma (P j) (P (j + 1)) vn lits s
      (xs j) (xs (j + 1)) stp)
    (cmp : ∀ j < i, ∀ stp, s.steps.val[(xs j).2.2.1.step.val]? = some stp →
      BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena (xs j).1) (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (R j) (xs j).2.1)
    (faEnd : Facts (xs i).1)
    (start : CohAt (Zn 0) (R 0) (H 0) cm ma vn (P 0) lits (pair (xs 0))) :
    CohAt (Zn i) (R i) (H i) cm ma vn (P i) lits (pair (xs i)) :=
  (walkP_coh frameStable_true s choices xs Zn R H P lits i iter prem cmp faEnd start.toP).toCohAt

/-- **`LIVE-COVER`** at a walk state (P1's (L)): the coherent valuation's environment covers every
value node a target-side location reaches. -/
theorem liveCover_of_cohAt {R : Reads} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAt Zn R hv cm ma vn pin lits a) (fa : Facts a.1) :
    ∃ E ρ φ, Coh Zn R a.1 a.2 E ρ φ ∧ BeamcProofs.CertCheck.Extend.OpqFree E ∧
      BeamcProofs.CertCheck.Live.LiveCover (wArena a.1) E a.2 := by
  obtain ⟨-, -, -, -, E, ρ, φ, hc, opq, cv, -, -, -⟩ := c
  obtain ⟨wf, -, no, sm, -⟩ := fa
  exact ⟨E, ρ, φ, hc, opq, fun x hx y hy hv =>
    cv x (.inl hx) a.1 ⟨List.prefix_refl _, id⟩ no sm wf y hy hv⟩

/-- **`LitsTrue` and `LitsLive`** at a walk state: the path's literals are true under the coherent
valuation and reach only live value nodes. -/
theorem lits_of_cohAt {R : Reads} {lits : certcheck_word.Lits} {a : Arena × MState}
    (c : CohAt Zn R hv cm ma vn pin lits a) (fa : Facts a.1) :
    ∃ E ρ φ, Coh Zn R a.1 a.2 E ρ φ ∧ LitsTrue ρ lits ∧
      BeamcProofs.CertCheck.Live.LitsLive (wArena a.1) E lits := by
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, -, lt, ll, -⟩ := c
  obtain ⟨wf, -, no, sm, -⟩ := fa
  exact ⟨E, ρ, φ, hc, lt, fun p hp y hy hv =>
    ll p hp a.1 ⟨List.prefix_refl _, id⟩ no sm wf y hy hv⟩

end BeamcProofs.RouteB.Checker.Walk
