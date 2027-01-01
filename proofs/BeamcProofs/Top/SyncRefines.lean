import BeamcProofs.Top.General
import BeamcProofs.Refine.SyncCommutes

/-!
# CUT-route backend simulation and `NativeRefinesCut` bridge (`Wall 1 A2`, Lead Option 1)

* `sourceStepCutResumed_eq_addSyncEdge`: `sourceStepCutResumed` and `addSyncEdge` are equal
  relations (`propext`).
* `BackendSimCut`: CUT analogue of `BackendSim` (`Top/Obligations.lean`), targeting `addSyncEdge`
  with explicit `drainPrefix`.
* `RankedSimulationRel.refinesCut`: derives `NativeRefinesCut` from a `RankedSimulationRel`
  against `addSyncEdge` (matching `RankedSimulationRel.refines`, `Top/Resumable.lean`).
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (StepFn VisiblePrefix accumulated eraseInternalEvents
  eraseInternalEvents_append)
open BeamcProofs.Top.General

/-- `sourceStepCutResumed` and `addSyncEdge` are the exact same relation. -/
theorem sourceStepCutResumed_iff_addSyncEdge {World : Type}
    (runtime : Runtime World) (names : List String)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (source : BeamToSsa.LiftGuard.SourceProgram) (s : State World) (tr : Trace) (s' : State World) :
    sourceStepCutResumed runtime names drainPrefix source s tr s' ↔
      addSyncEdge runtime (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a)
        drainPrefix (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep runtime source))) s tr s' := by
  constructor
  · rintro (⟨h⟩ | ⟨h⟩)
    · exact .inl h
    · exact .inr ⟨rfl, _, _, h, rfl⟩
  · rintro (h | ⟨rfl, pending, w', h, rfl⟩)
    · exact .base h
    · exact .sync h

theorem sourceStepCutResumed_eq_addSyncEdge {World : Type}
    (runtime : Runtime World) (names : List String)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (source : BeamToSsa.LiftGuard.SourceProgram) :
    sourceStepCutResumed runtime names drainPrefix source =
      addSyncEdge runtime (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a)
        drainPrefix (resumeStep (stripStep (BeamToSsa.LiftGuard.sourceStep runtime source))) := by
  funext s tr s'
  exact propext (sourceStepCutResumed_iff_addSyncEdge runtime names drainPrefix source s tr s')

/-- The CUT backend simulation interface: exact analogue of `BackendSim`, targeting
`addSyncEdge` over the stripped, resumed `FullSsa.step` with explicit `drainPrefix`. -/
structure BackendSimCut {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (lowered : FullSsa.Program) : Prop where
  simulates : ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point →
    SafeFromCut
      (addSyncEdge model.runtime
        (fun m f a => F0Commutes (model.link.names.getD m "") (model.link.names.getD f "") a)
        drainPrefix (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
      (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
    ∃ sim : RankedSimulationRel
        (stripEdge (NativeEdge isa reds model obj))
        (EventFinal model.abi.strip)
        (addSyncEdge model.runtime
          (fun m f a => F0Commutes (model.link.names.getD m "") (model.link.names.getD f "") a)
          drainPrefix (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
        (stepEnds (resumeStep (stripStep (FullSsa.step model.runtime lowered)))),
      sim.related native (State.initial point process call.args) []
  progress : ∀ call process native, model.boot obj call process native → ∀ point,
    call.entry lowered = some point →
    SafeFromCut
      (addSyncEdge model.runtime
        (fun m f a => F0Commutes (model.link.names.getD m "") (model.link.names.getD f "") a)
        drainPrefix (resumeStep (stripStep (FullSsa.step model.runtime lowered))))
      (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
    ∀ trace reached, EventPath (NativeEdge isa reds model obj) native trace reached →
      (∃ events next, NativeEdge isa reds model obj reached events next) ∨
        (∃ last final, EventFinal model.abi reached last final) ∨ model.abi.failStopAt reached.cpu ∨
          ∃ e, model.abi.envEndAt reached.cpu reached.world e

private theorem prefix_cat' {a b c : Trace} (lower : b <+: c) : a ++ b <+: a ++ c :=
  (List.prefix_append_right_inj a).mpr lower

/-- Lift a `NativeRefinesCut` along a relation equality. -/
theorem NativeRefinesCut.congr_srcEdge {S World : Type}
    {edge : EventState S World → Trace → EventState S World → Prop}
    {abi : EventABI S World} {native : EventState S World}
    {srcEdge₁ srcEdge₂ : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {srcBlock : State World → Trace → State World → Prop}
    {start : State World}
    (heq : srcEdge₁ = srcEdge₂)
    (h : NativeRefinesCut edge abi native srcEdge₁ srcEnds srcBlock start) :
    NativeRefinesCut edge abi native srcEdge₂ srcEnds srcBlock start := by
  subst heq
  exact h

/-! ## Flattening an infinite chain of `RelSeg`s into a `RelInfiniteRun` -/

/-- Zero-length `RelSeg` preserves state and emits an empty trace. -/
private theorem relSeg_zero_eq {S : Type} {rel : S → Trace → S → Prop}
    {a b : S} {t : Trace} (h : RelSeg rel a 0 t b) : a = b ∧ t = [] := by
  cases h with
  | nil _ => exact ⟨rfl, rfl⟩

/-- Extract the `j`-th intermediate state and step trace from a `RelSeg`. -/
private theorem relSeg_at {S : Type} {rel : S → Trace → S → Prop}
    {a b : S} {k : Nat} {tr : Trace} (seg : RelSeg rel a k tr b) :
    ∃ (st : Nat → S) (ev : Nat → Trace),
      st 0 = a ∧ st k = b ∧
      (∀ j < k, rel (st j) (ev j) (st (j + 1))) ∧
      accumulated ev k = tr := by
  induction seg with
  | nil s =>
    exact ⟨fun _ => s, fun _ => [], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | @cons x y z n hd tl step rest ih =>
    obtain ⟨st, ev, h0, hn, hsteps, hacc⟩ := ih
    refine ⟨fun j => match j with | 0 => x | j + 1 => st j,
            fun j => match j with | 0 => hd | j + 1 => ev j,
            rfl, hn, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [h0] using step
      | succ j => exact hsteps j (by omega)
    · have hacc_shift : ∀ m, accumulated (fun j => match j with | 0 => hd | j + 1 => ev j) (m + 1) =
          hd ++ accumulated ev m := by
        intro m
        induction m with
        | zero => simp [accumulated]
        | succ m ihm =>
          show accumulated (fun j => match j with | 0 => hd | j + 1 => ev j) (m + 1) ++ ev m =
            hd ++ (accumulated ev m ++ ev m)
          rw [ihm, List.append_assoc]
      rw [hacc_shift n, hacc]

/-- Helper: given an infinite sequence of nonempty `RelSeg`s (with zero-length segments allowed
as long as a positive step always occurs eventually), construct the single `RelInfiniteRun`. -/
theorem flatten_relSegs {S : Type} {rel : S → Trace → S → Prop}
    (s : Nat → S) (k : Nat → Nat) (tr : Nat → Trace)
    (seg : ∀ i, RelSeg rel (s i) (k i) (tr i) (s (i + 1)))
    (progress : ∀ i, ∃ t, 0 < k (i + t)) :
    ∃ (originStates : Nat → S) (originEvents : Nat → Trace),
      RelInfiniteRun rel (s 0) originStates originEvents ∧
      ∀ visible,
        BeamcProofs.Opt.FullPassSound.VisiblePrefix originEvents visible ↔
        BeamcProofs.Opt.FullPassSound.VisiblePrefix tr visible := by
  -- Accumulate step counts: total i = k 0 + ... + k (i - 1)
  let total : Nat → Nat := fun i => Nat.rec 0 (fun j acc => acc + k j) i
  have total_zero : total 0 = 0 := rfl
  have total_succ : ∀ i, total (i + 1) = total i + k i := fun _ => rfl
  have total_mono : ∀ {a b}, a ≤ b → total a ≤ total b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [total_succ]; omega
  -- `total` is unbounded because `progress` guarantees a positive increment after every `i`.
  have total_unbounded : ∀ n, ∃ i, n < total i := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t, ht⟩ := progress 0
      refine ⟨t + 1, ?_⟩
      rw [total_succ]
      have : k (0 + t) = k t := by simp
      omega
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨t, ht⟩ := progress i
      refine ⟨i + t + 1, ?_⟩
      have hle : total i ≤ total (i + t) := total_mono (by omega)
      rw [total_succ]
      omega
  -- Choose the unique block `blk n` with `total (blk n) ≤ n < total (blk n + 1)`.
  classical
  have blk_ex : ∀ n, ∃ i, n < total (i + 1) := by
    intro n
    obtain ⟨i, hi⟩ := total_unbounded n
    cases i with
    | zero => rw [total_zero] at hi; omega
    | succ i => exact ⟨i, hi⟩
  let blk : Nat → Nat := fun n => Nat.find (blk_ex n)
  have blk_hi : ∀ n, n < total (blk n + 1) := fun n => Nat.find_spec (blk_ex n)
  have blk_lo : ∀ n, total (blk n) ≤ n := by
    intro n
    cases h : blk n with
    | zero => rw [total_zero]; exact Nat.zero_le _
    | succ i =>
      have hnot := Nat.find_min (blk_ex n) (m := i) (by change i < blk n; omega)
      omega
  -- Extract per-segment state and event arrays.
  let segSt : ∀ i, Nat → S := fun i => Classical.choose (relSeg_at (seg i))
  let segEv : ∀ i, Nat → Trace := fun i => Classical.choose (Classical.choose_spec (relSeg_at (seg i)))
  have segSpec : ∀ i,
      segSt i 0 = s i ∧ segSt i (k i) = s (i + 1) ∧
      (∀ j < k i, rel (segSt i j) (segEv i j) (segSt i (j + 1))) ∧
      accumulated (segEv i) (k i) = tr i :=
    fun i => Classical.choose_spec (Classical.choose_spec (relSeg_at (seg i)))
  let originStates : Nat → S := fun n => segSt (blk n) (n - total (blk n))
  let originEvents : Nat → Trace := fun n => segEv (blk n) (n - total (blk n))
  have origin_zero : originStates 0 = s 0 := by
    have hlo := blk_lo 0
    have hhi := blk_hi 0
    have heq : 0 - total (blk 0) = 0 := by omega
    show segSt (blk 0) (0 - total (blk 0)) = s 0
    rw [heq, (segSpec (blk 0)).1]
    have : ∀ j, total j = 0 → s j = s 0 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [total_succ] at hj
        have hkj : k j = 0 := by omega
        have hprev := ih (by omega)
        have hseg := seg j
        rw [hkj] at hseg
        exact (relSeg_zero_eq hseg).1.symm.trans hprev
    exact this (blk 0) (by omega)
  have origin_step : ∀ n, rel (originStates n) (originEvents n) (originStates (n + 1)) := by
    intro n
    have hlo := blk_lo n
    have hhi := blk_hi n
    have hj : n - total (blk n) < k (blk n) := by rw [total_succ] at hhi; omega
    have hst := (segSpec (blk n)).2.2.1 (n - total (blk n)) hj
    show rel (segSt (blk n) (n - total (blk n))) (segEv (blk n) (n - total (blk n)))
      (segSt (blk (n + 1)) (n + 1 - total (blk (n + 1))))
    have hnext : segSt (blk n) (n - total (blk n) + 1) = segSt (blk (n + 1)) (n + 1 - total (blk (n + 1))) := by
      by_cases hsame : n + 1 < total (blk n + 1)
      · have hblk_eq : blk (n + 1) = blk n := by
          apply Nat.le_antisymm
          · exact Nat.find_min' (blk_ex (n + 1)) hsame
          · by_contra hlt
            push Not at hlt
            have h1 := blk_hi (n + 1)
            have h2 := total_mono (a := blk (n + 1) + 1) (b := blk n) (by omega)
            omega
        rw [hblk_eq]
        congr 1; omega
      · have heq : n + 1 = total (blk n + 1) := by omega
        have hj_end : n - total (blk n) + 1 = k (blk n) := by rw [total_succ] at hhi heq; omega
        rw [hj_end, (segSpec (blk n)).2.1]
        have hlo' := blk_lo (n + 1)
        have hhi' := blk_hi (n + 1)
        have hge : blk n + 1 ≤ blk (n + 1) := by
          by_contra hlt; push Not at hlt
          have h2 := total_mono (a := blk (n + 1) + 1) (b := blk n + 1) (by omega)
          omega
        have hzero : n + 1 - total (blk (n + 1)) = 0 := by
          have hle : total (blk n + 1) ≤ total (blk (n + 1)) := total_mono hge
          omega
        rw [hzero, (segSpec (blk (n + 1))).1]
        have : ∀ a b, a ≤ b → total a = total b → s b = s a := by
          intro a b hab ht
          induction hab with
          | refl => rfl
          | @step m _ ih =>
            rw [total_succ] at ht
            have hle := total_mono (a := a) (b := m) ‹_›
            have hkm : k m = 0 := by omega
            have hseg := seg m
            rw [hkm] at hseg
            exact (relSeg_zero_eq hseg).1.symm.trans (ih (by omega))
        exact (this (blk n + 1) (blk (n + 1)) hge (by omega)).symm
    rw [← hnext]
    exact hst
  -- Show accumulated originEvents (total i) = accumulated tr i.
  have acc_eq : ∀ i, accumulated originEvents (total i) = accumulated tr i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hseg_acc : ∀ m, m ≤ k i →
          accumulated originEvents (total i + m) =
          accumulated originEvents (total i) ++ accumulated (segEv i) m := by
        intro m hm
        induction m with
        | zero => simp [accumulated]
        | succ m ihm =>
          have hlt : total i + m < total (i + 1) := by rw [total_succ]; omega
          have hblk_eq : blk (total i + m) = i := by
            apply Nat.le_antisymm
            · exact Nat.find_min' (blk_ex (total i + m)) hlt
            · by_contra hgt; push Not at hgt
              have h1 := blk_hi (total i + m)
              have h2 := total_mono (a := blk (total i + m) + 1) (b := i) (by omega)
              omega
          show accumulated originEvents (total i + m) ++ originEvents (total i + m) =
            accumulated originEvents (total i) ++ (accumulated (segEv i) m ++ segEv i m)
          rw [ihm (by omega), List.append_assoc]
          congr 2
          show segEv (blk (total i + m)) (total i + m - total (blk (total i + m))) = segEv i m
          rw [hblk_eq]; congr 1; omega
      rw [total_succ, hseg_acc (k i) (Nat.le_refl _), ih, (segSpec i).2.2.2]
      rfl
  refine ⟨originStates, originEvents, ⟨origin_zero, origin_step⟩, fun visible => ?_⟩
  constructor
  · rintro ⟨n, hpref⟩
    refine ⟨blk n + 1, ?_⟩
    rw [← acc_eq (blk n + 1)]
    have hle : n ≤ total (blk n + 1) := Nat.le_of_lt (blk_hi n)
    have hsub_of_le : ∀ {a b}, a ≤ b → accumulated originEvents a <+: accumulated originEvents b := by
      intro a b hab
      induction hab with
      | refl => exact List.prefix_refl _
      | @step m _ ih =>
        exact List.IsPrefix.trans ih ⟨originEvents m, rfl⟩
    have hsub : accumulated originEvents n <+: accumulated originEvents (total (blk n + 1)) :=
      hsub_of_le hle
    obtain ⟨suffix, hsuffix⟩ := hpref
    obtain ⟨rest, hrest⟩ := hsub
    refine ⟨suffix ++ eraseInternalEvents rest, ?_⟩
    rw [← hrest, eraseInternalEvents_append, hsuffix, List.append_assoc]
  · rintro ⟨i, hpref⟩
    exact ⟨total i, by rwa [acc_eq i]⟩

/-- Relational analogue of `RankedSimulationRel.path_segment` (does not assume `srcEdge` is a
`StepFn`). -/
private theorem path_segment_rel {X Y : Type} {e : X → Trace → X → Prop}
    {f : X → Trace → Final → Prop} {srcEdge : Y → Trace → Y → Prop}
    {g : Y → Trace → Final → Prop} (sim : RankedSimulationRel e f srcEdge g)
    {x : X} {y : Y} {owed : Trace} (related : sim.related x y owed) {trace : Trace} {x' : X}
    (path : EventPath e x trace x') :
    ∃ k sourceTrace y' owed', RelSeg srcEdge y k sourceTrace y' ∧
      eraseInternalEvents (owed ++ trace) = eraseInternalEvents (sourceTrace ++ owed') ∧
      sim.related x' y' owed' := by
  induction path generalizing y owed with
  | refl => exact ⟨0, [], y, owed, .nil y, by simp, related⟩
  | step first _ ih =>
    obtain ⟨k, early, y₁, owed₁, segment, after, projected, _⟩ := sim.continuing related trivial first
    obtain ⟨k', late, y₂, owed₂, rest, same, final⟩ := ih after
    refine ⟨k + k', early ++ late, y₂, owed₂, segment.append rest, ?_, final⟩
    simp only [eraseInternalEvents_append, List.append_assoc] at projected same ⊢
    rw [← List.append_assoc, projected, List.append_assoc, same]

/-- **Lag-free `RankedSimulationRel` → `NativeRefinesCut`** over any relational `srcEdge`
(including `addSyncEdge` and `sourceStepCutResumed`). Does NOT assume determinism of `srcEdge`. -/
theorem RankedSimulationRel.refinesCut_lagFree {St World : Type}
    {edge : EventState St World → Trace → EventState St World → Prop}
    {abi : EventABI St World}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {srcBlock : State World → Trace → State World → Prop}
    (sim : RankedSimulationRel edge (EventFinal abi) srcEdge srcEnds)
    (lagFree : ∀ {n s owed}, sim.related n s owed → owed = [])
    {native : EventState St World} {start : State World}
    (initial : sim.related native start [])
    (progress : ∀ trace reached, EventPath edge native trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e) :
    NativeRefinesCut edge abi native srcEdge srcEnds srcBlock start where
  prefixes trace reached path := by
    obtain ⟨k, sourceTrace, s, owed, seg, same, here⟩ := path_segment_rel sim initial path
    obtain rfl := lagFree here
    rw [List.nil_append] at same
    refine ⟨k, sourceTrace, s, seg, .inl ?_⟩
    simp only [List.append_nil] at same
    rw [same]
  terminal trace reached last final path ended := by
    obtain ⟨k, sourceTrace, s, owed, seg, same, here⟩ := path_segment_rel sim initial path
    obtain rfl := lagFree here
    obtain ⟨k', before, s', lastSource, rest, done, projected⟩ := sim.finished here trivial ended
    refine ⟨k + k', sourceTrace ++ before, s', lastSource, seg.append rest, done, ?_⟩
    rw [List.nil_append] at same
    simp only [eraseInternalEvents_append, List.append_assoc, List.nil_append] at same projected ⊢
    have same' : eraseInternalEvents trace = eraseInternalEvents sourceTrace := by
      simpa [eraseInternalEvents] using same
    rw [projected, same']
  progress trace reached path := progress trace reached path
  diverges states events run := by
    have init0 : sim.related (states 0) start [] := by rw [run.1]; exact initial
    classical
    have stepEx : ∀ (i : Nat) {s}, sim.related (states i) s [] →
        ∃ (k : Nat) (tr : Trace) (s' : State World),
          RelSeg srcEdge s k tr s' ∧ sim.related (states (i + 1)) s' [] ∧
          eraseInternalEvents (events i) = eraseInternalEvents tr ∧
          (k = 0 → sim.lt (sim.rank (states (i + 1)) s' []) (sim.rank (states i) s [])) := by
      intro i s rel
      obtain ⟨k, tr, s', owed', seg, rel', eq, drop⟩ := sim.continuing rel trivial (run.2 i)
      obtain rfl := lagFree rel'
      exact ⟨k, tr, s', seg, rel', by simpa using eq, drop⟩
    let ch : ∀ i, { s : State World // sim.related (states i) s [] } :=
      Nat.rec ⟨start, init0⟩ fun i prev =>
        let spec := stepEx i prev.2
        ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec spec)),
         (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec spec))).2.1⟩
    let k : Nat → Nat := fun i => Classical.choose (stepEx i (ch i).2)
    let tr : Nat → Trace := fun i => Classical.choose (Classical.choose_spec (stepEx i (ch i).2))
    have chSpec : ∀ i,
        RelSeg srcEdge (ch i).1 (k i) (tr i) (ch (i + 1)).1 ∧
        eraseInternalEvents (events i) = eraseInternalEvents (tr i) ∧
        (k i = 0 → sim.lt (sim.rank (states (i + 1)) (ch (i + 1)).1 []) (sim.rank (states i) (ch i).1 [])) := by
      intro i
      have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (stepEx i (ch i).2)))
      exact ⟨h.1, h.2.2.1, h.2.2.2⟩
    have movesEventually : ∀ i, ∃ t, 0 < k (i + t) := by
      intro i
      suffices all : ∀ r i, sim.rank (states i) (ch i).1 [] = r → ∃ t, 0 < k (i + t) from all _ i rfl
      intro r
      refine sim.wf.induction (C := fun r => ∀ i, sim.rank (states i) (ch i).1 [] = r → ∃ t, 0 < k (i + t)) r ?_
      intro r ih i ranked
      by_cases hpos : 0 < k i
      · exact ⟨0, hpos⟩
      · have hzero : k i = 0 := by omega
        have hlt := (chSpec i).2.2 hzero
        rw [ranked] at hlt
        obtain ⟨t, ht⟩ := ih _ hlt (i + 1) rfl
        exact ⟨t + 1, by rw [show i + (t + 1) = i + 1 + t by omega]; exact ht⟩
    obtain ⟨originStates, originEvents, hrun, hvis⟩ :=
      flatten_relSegs (fun i => (ch i).1) k tr (fun i => (chSpec i).1) movesEventually
    refine .inl ⟨originStates, originEvents, hrun, fun visible => ?_⟩
    rw [hvis]
    have hacc : ∀ n, eraseInternalEvents (accumulated tr n) = eraseInternalEvents (accumulated events n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [accumulated, eraseInternalEvents_append, ih, (chSpec n).2.1]
    constructor <;> rintro ⟨n, h⟩ <;> refine ⟨n, ?_⟩
    · rwa [← hacc n]
    · rwa [hacc n]

/-- **Prefixes field of `NativeRefinesCut` with arbitrary `owed` lag** (no `lagFree` or
determinism assumption). -/
theorem RankedSimulationRel.prefixesCut {St World : Type}
    {edge : EventState St World → Trace → EventState St World → Prop}
    {abi : EventABI St World}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    (sim : RankedSimulationRel edge (EventFinal abi) srcEdge srcEnds)
    {native : EventState St World} {start : State World}
    (initial : sim.related native start [])
    {trace : Trace} {reached : EventState St World}
    (path : EventPath edge native trace reached) :
    ∃ k events s', RelSeg srcEdge start k events s' ∧
      (eraseInternalEvents trace <+: eraseInternalEvents events ∨
        ∃ last final, srcEnds s' last final ∧
          eraseInternalEvents trace <+: eraseInternalEvents (events ++ last)) := by
  obtain ⟨k, sourceTrace, s, owed, seg, same, here⟩ := path_segment_rel sim initial path
  obtain ⟨k', more, stop, extra, outcome⟩ := sim.realized here trivial
  rw [List.nil_append] at same
  refine ⟨k + k', sourceTrace ++ more, stop, seg.append extra, ?_⟩
  rcases outcome with covered | ⟨last, final, done, covered⟩
  · left
    rw [same]
    simp only [eraseInternalEvents_append] at covered ⊢
    exact prefix_cat' covered
  · right
    refine ⟨last, final, done, ?_⟩
    rw [same]
    simp only [eraseInternalEvents_append, List.append_assoc] at covered ⊢
    exact prefix_cat' covered

/-- **Terminal field of `NativeRefinesCut` with arbitrary `owed` lag** (no `lagFree` or
determinism assumption). -/
theorem RankedSimulationRel.terminalCut {St World : Type}
    {edge : EventState St World → Trace → EventState St World → Prop}
    {abi : EventABI St World}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    (sim : RankedSimulationRel edge (EventFinal abi) srcEdge srcEnds)
    {native : EventState St World} {start : State World}
    (initial : sim.related native start [])
    {trace last : Trace} {reached : EventState St World} {final : Final}
    (path : EventPath edge native trace reached)
    (ended : EventFinal abi reached last final) :
    ∃ k before s' last', RelSeg srcEdge start k before s' ∧ srcEnds s' last' final ∧
      eraseInternalEvents (before ++ last') = eraseInternalEvents (trace ++ last) := by
  obtain ⟨k, sourceTrace, s, owed, seg, same, here⟩ := path_segment_rel sim initial path
  obtain ⟨k', before, s', lastSource, rest, done, projected⟩ := sim.finished here trivial ended
  refine ⟨k + k', sourceTrace ++ before, s', lastSource, seg.append rest, done, ?_⟩
  rw [List.nil_append] at same
  simp only [eraseInternalEvents_append, List.append_assoc] at same projected ⊢
  rw [projected, ← List.append_assoc, ← same]

/-- **Lag-flushing `RankedSimulationRel` → `NativeRefinesCut`** over any relational `srcEdge`:
handles arbitrary `owed` lag on finite paths (`prefixesCut`, `terminalCut`) and any infinite run
whose lag eventually returns to `[]` (`hflush`). -/
theorem RankedSimulationRel.refinesCut_of_flush {St World : Type}
    {edge : EventState St World → Trace → EventState St World → Prop}
    {abi : EventABI St World}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {srcBlock : State World → Trace → State World → Prop}
    (sim : RankedSimulationRel edge (EventFinal abi) srcEdge srcEnds)
    {native : EventState St World} {start : State World}
    (initial : sim.related native start [])
    (progress : ∀ trace reached, EventPath edge native trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e)
    (hflush : ∀ (states : Nat → EventState St World) (events : Nat → Trace),
      NativeInfiniteRun edge native states events →
      ∃ (s : Nat → State World) (owed : Nat → Trace) (k : Nat → Nat) (tr : Nat → Trace),
        s 0 = start ∧ owed 0 = [] ∧
        (∀ i, RelSeg srcEdge (s i) (k i) (tr i) (s (i + 1))) ∧
        (∀ i, sim.related (states i) (s i) (owed i)) ∧
        (∀ i, eraseInternalEvents (owed i ++ events i) = eraseInternalEvents (tr i ++ owed (i + 1))) ∧
        (∀ i, ∃ t, 0 < k (i + t)) ∧
        (∀ i, ∃ t, owed (i + t) = [])) :
    NativeRefinesCut edge abi native srcEdge srcEnds srcBlock start where
  prefixes _ _ path := sim.prefixesCut initial path
  terminal _ _ _ _ path ended := sim.terminalCut initial path ended
  progress := progress
  diverges states events run := by
    obtain ⟨s, owed, k, tr, hs0, ho0, hseg, _, heq, hmove, hfl⟩ := hflush states events run
    obtain ⟨originStates, originEvents, hrun, hvis⟩ := flatten_relSegs s k tr hseg hmove
    have hacc : ∀ n, eraseInternalEvents (accumulated events n) =
        eraseInternalEvents (accumulated tr n ++ owed n) := by
      intro n
      induction n with
      | zero => simp [accumulated, ho0]
      | succ n ih =>
        have hstep := heq n
        simp only [accumulated, eraseInternalEvents_append, List.append_assoc] at ih hstep ⊢
        rw [ih, List.append_assoc, hstep]
    refine .inl ⟨originStates, originEvents, by rw [← hs0]; exact hrun, fun visible => ?_⟩
    rw [hvis]
    constructor
    · rintro ⟨n, hpref⟩
      refine ⟨n, ?_⟩
      obtain ⟨suffix, hsuffix⟩ := hpref
      refine ⟨suffix ++ eraseInternalEvents (owed n), ?_⟩
      rw [hacc n, eraseInternalEvents_append, hsuffix, List.append_assoc]
    · rintro ⟨n, hpref⟩
      obtain ⟨t, ht⟩ := hfl n
      refine ⟨n + t, ?_⟩
      have hsub : accumulated events n <+: accumulated events (n + t) := by
        clear hpref ht
        induction t with
        | zero => exact List.prefix_refl _
        | succ t ih => exact List.IsPrefix.trans ih ⟨events (n + t), rfl⟩
      obtain ⟨suffix, hsuffix⟩ := hpref
      obtain ⟨rest, hrest⟩ := hsub
      have hacc_nt := hacc (n + t)
      rw [ht, List.append_nil] at hacc_nt
      refine ⟨suffix ++ eraseInternalEvents rest, ?_⟩
      rw [← hacc_nt, ← hrest, eraseInternalEvents_append, hsuffix, List.append_assoc]

/-! ## Composing `NativeRefinesCut` through a `ResumableHopSyncAt` -/

/-- `ResumableHopSyncAt` commutes with `stripStep` (stack-trace erasure leaves `related` unchanged). -/
noncomputable def ResumableHopSyncAt.strip {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncSrc : State World → Prop}
    {target source : Opt.FullPassSound.StepFn (State World)}
    {targetStart sourceStart : State World}
    (hs : ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart) :
    ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      (stripStep target) (stripStep source) targetStart sourceStart where
  hop := hs.hop.strip
  sync := hs.sync

/-- Enlarge `srcEdge` inside `NativeRefinesCut` (e.g. `addSyncEdgeAt` → `addSyncEdge`). -/
theorem NativeRefinesCut.mono_srcEdge {S World : Type}
    {edge : EventState S World → Trace → EventState S World → Prop}
    {abi : EventABI S World} {native : EventState S World}
    {srcEdge₁ srcEdge₂ : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {srcBlock : State World → Trace → State World → Prop}
    {start : State World}
    (hmono : ∀ {a tr b}, srcEdge₁ a tr b → srcEdge₂ a tr b)
    (h : NativeRefinesCut edge abi native srcEdge₁ srcEnds srcBlock start) :
    NativeRefinesCut edge abi native srcEdge₂ srcEnds srcBlock start where
  prefixes trace reached path := by
    obtain ⟨k, ev, s', seg, out⟩ := h.prefixes trace reached path
    exact ⟨k, ev, s', seg.mono hmono, out⟩
  terminal trace reached last final path ended := by
    obtain ⟨k, before, s', last', seg, done, eq⟩ := h.terminal trace reached last final path ended
    exact ⟨k, before, s', last', seg.mono hmono, done, eq⟩
  progress := h.progress
  diverges states events run := by
    rcases h.diverges states events run with ⟨os, oe, ⟨h0, hstep⟩, hvis⟩ |
      ⟨blocked, ⟨k, pre, s, tr, t, seg, hblk, hbeq⟩, hvis⟩
    · exact .inl ⟨os, oe, ⟨h0, fun n => hmono (hstep n)⟩, hvis⟩
    · exact .inr ⟨blocked, ⟨k, pre, s, tr, t, seg.mono hmono, hblk, hbeq⟩, hvis⟩

/-- Lift a single `addSyncEdgeAt` step through `ResumableHopSyncAt`, returning a `RelSeg` on the
source with identical visible events and the new relation witness. -/
private theorem step_replay_syncAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncSrc : State World → Prop}
    {target source : Opt.FullPassSound.StepFn (State World)}
    {targetStart sourceStart : State World}
    (hs : ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart)
    {t t' s : State World} {tr : Trace}
    (step : addSyncEdgeAt runtime commutes drainPrefix canSyncTgt (resumeStep target) t tr t')
    (rel : hs.hop.sim.related t s) :
    ∃ k srcTr s',
      RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source)) s k srcTr s' ∧
      hs.hop.sim.related t' s' ∧
      eraseInternalEvents srcTr = eraseInternalEvents tr ∧
      (k = 0 → hs.hop.sim.lt (hs.hop.sim.rank t' s') (hs.hop.sim.rank t s)) := by
  rcases step with base | ⟨hct, rfl, pending, w', hsync, rfl⟩
  · obtain ⟨k, srcTr, s', seg, rel', eq, hdec⟩ := hs.hop.sim.continuing rel base
    exact ⟨k, srcTr, s', seg.toAddSyncEdgeAt, rel', eq, hdec⟩
  · have hsyncS : SyncStep runtime s.process.pid commutes drainPrefix s.process.world pending w' := by
      rw [← hs.sync.pid_eq rel hct, ← hs.sync.world_eq rel hct]
      exact hsync
    have hcs := hs.sync.canSync_src rel hct
    have rel' := hs.sync.drain rel hct hsyncS
    exact ⟨1, [], drainState s pending w',
      by simpa using RelSeg.cons (edge := addSyncEdgeAt runtime commutes drainPrefix canSyncSrc
          (resumeStep source)) (Or.inr ⟨hcs, rfl, pending, w', hsyncS, rfl⟩) (.nil _),
      rel', rfl, fun h => absurd h (Nat.one_ne_zero)⟩

/-- Replay an infinite `addSyncEdgeAt` run through a `ResumableHopSyncAt`: the source always moves
infinitely often (stuttering base steps strictly decrease `rank`, and `SyncStep` emits `k = 1`). -/
private theorem replay_infinite_syncAt {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncSrc : State World → Prop}
    {target source : Opt.FullPassSound.StepFn (State World)}
    {targetStart sourceStart : State World}
    (hs : ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart)
    (os : Nat → State World) (oe : Nat → Trace)
    (h0 : os 0 = targetStart)
    (hstep : ∀ n, addSyncEdgeAt runtime commutes drainPrefix canSyncTgt (resumeStep target)
      (os n) (oe n) (os (n + 1))) :
    ∃ (ss : Nat → State World) (se : Nat → Trace),
      ss 0 = sourceStart ∧
      (∀ n, addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source)
        (ss n) (se n) (ss (n + 1))) ∧
      ∀ visible, Opt.FullPassSound.VisiblePrefix se visible ↔
        Opt.FullPassSound.VisiblePrefix oe visible := by
  let P : Nat → State World → Prop := fun n s => hs.hop.sim.related (os n) s
  have hP0 : P 0 sourceStart := by
    show hs.hop.sim.related (os 0) sourceStart
    rw [h0]; exact hs.hop.initial
  let nextS : ∀ n (st : { x // P n x }),
      Σ (k : Nat) (tr : Trace) (s' : { x // P (n + 1) x }),
        PLift (RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source))
          st.1 k tr s'.1 ∧
          eraseInternalEvents tr = eraseInternalEvents (oe n) ∧
          (k = 0 → hs.hop.sim.lt (hs.hop.sim.rank (os (n + 1)) s'.1) (hs.hop.sim.rank (os n) st.1))) := by
    intro n st
    classical
    have hex := step_replay_syncAt hs (hstep n) st.2
    let k := Classical.choose hex
    have hex1 := Classical.choose_spec hex
    let tr := Classical.choose hex1
    have hex2 := Classical.choose_spec hex1
    let s' := Classical.choose hex2
    have hspec := Classical.choose_spec hex2
    exact ⟨k, tr, ⟨s', hspec.2.1⟩, ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩⟩
  let seq : ∀ n, { st // P n st } := fun n =>
    Nat.rec ⟨sourceStart, hP0⟩ (fun m cur => (nextS m cur).2.2.1) n
  let k : Nat → Nat := fun n => (nextS n (seq n)).1
  let tr : Nat → Trace := fun n => (nextS n (seq n)).2.1
  let s : Nat → State World := fun n => (seq n).1
  have hseg : ∀ n, RelSeg (addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source))
      (s n) (k n) (tr n) (s (n + 1)) := fun n => (nextS n (seq n)).2.2.2.down.1
  have heq : ∀ n, eraseInternalEvents (tr n) = eraseInternalEvents (oe n) :=
    fun n => (nextS n (seq n)).2.2.2.down.2.1
  have hdec : ∀ n, k n = 0 →
      hs.hop.sim.lt (hs.hop.sim.rank (os (n + 1)) (s (n + 1))) (hs.hop.sim.rank (os n) (s n)) :=
    fun n hk => (nextS n (seq n)).2.2.2.down.2.2 hk
  have hmove : ∀ i, ∃ t, 0 < k (i + t) := by
    have go : ∀ r, ∀ i, hs.hop.sim.rank (os i) (s i) = r → ∃ t, 0 < k (i + t) := by
      intro r
      refine hs.hop.sim.wf.induction (C := fun r => ∀ i, hs.hop.sim.rank (os i) (s i) = r →
          ∃ t, 0 < k (i + t)) r ?_
      intro r ih i hr
      by_cases hpos : 0 < k i
      · exact ⟨0, by simpa using hpos⟩
      · have hk0 : k i = 0 := Nat.eq_zero_of_not_pos hpos
        have hlt : hs.hop.sim.lt (hs.hop.sim.rank (os (i + 1)) (s (i + 1))) r := by
          rw [← hr]; exact hdec i hk0
        obtain ⟨t, ht⟩ := ih _ hlt (i + 1) rfl
        refine ⟨t + 1, ?_⟩
        rw [show i + (t + 1) = (i + 1) + t by omega]
        exact ht
    intro i
    exact go _ i rfl
  obtain ⟨ss, se, hrun, hvis⟩ := flatten_relSegs s k tr hseg hmove
  have hacc : ∀ n, eraseInternalEvents (accumulated tr n) =
      eraseInternalEvents (accumulated oe n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show eraseInternalEvents (accumulated tr n ++ tr n) =
        eraseInternalEvents (accumulated oe n ++ oe n)
      rw [eraseInternalEvents_append, eraseInternalEvents_append, ih, heq n]
  refine ⟨ss, se, hrun.1, hrun.2, fun visible => ?_⟩
  rw [hvis]
  exact exists_congr fun n => by rw [hacc n]

/-- **Compose `NativeRefinesCut` through a `ResumableHopSyncAt`** (on `addSyncEdgeAt`, matching
`stripStep`). -/
theorem NativeRefinesCut.composeHopSyncAt {St World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {canSyncTgt canSyncSrc : State World → Prop}
    {edge : EventState St World → Trace → EventState St World → Prop}
    {abi : EventABI St World} {native : EventState St World}
    {target source : Opt.FullPassSound.StepFn (State World)}
    {targetStart sourceStart : State World}
    (h : NativeRefinesCut edge abi native
      (addSyncEdgeAt runtime commutes drainPrefix canSyncTgt (resumeStep target))
      (stepEnds (resumeStep target))
      (fun s tr s' => target s = .blocked tr s')
      targetStart)
    (hs : ResumableHopSyncAt runtime commutes drainPrefix canSyncTgt canSyncSrc
      target source targetStart sourceStart)
    (hsusp : ∀ {t s tr t'}, hs.hop.sim.related t s → target t = .blocked tr t' →
      ∃ m midTr s' srcTr s'',
        Opt.FullPassSound.Segment (resumeStep source) s m midTr s' ∧
        source s' = .blocked srcTr s'' ∧
        eraseInternalEvents (midTr ++ srcTr) = eraseInternalEvents tr) :
    NativeRefinesCut edge abi native
      (addSyncEdgeAt runtime commutes drainPrefix canSyncSrc (resumeStep source))
      (stepEnds (resumeStep source))
      (fun s tr s' => source s = .blocked tr s')
      sourceStart where
  prefixes trace reached path := by
    obtain ⟨k, events, t', seg, hpref | ⟨last, final, done, hpref⟩⟩ := h.prefixes trace reached path
    · obtain ⟨k', srcTr, s', seg', _, eq⟩ := hs.replay seg hs.hop.initial
      refine ⟨k', srcTr, s', seg', .inl ?_⟩
      rwa [eq]
    · obtain ⟨k', srcTr, s', seg', rel', eq⟩ := hs.replay seg hs.hop.initial
      obtain ⟨m, before, last', s'', seg2, done', eq2⟩ := hs.hop.sim.finished rel' done
      refine ⟨k' + m, srcTr ++ before, s'', seg'.append seg2.toAddSyncEdgeAt,
        .inr ⟨last', final, done', ?_⟩⟩
      simp only [eraseInternalEvents_append, List.append_assoc] at eq eq2 hpref ⊢
      rwa [eq, eq2]
  terminal trace reached last final path ended := by
    obtain ⟨k, before, t', last', seg, done, eq⟩ := h.terminal trace reached last final path ended
    obtain ⟨k', srcTr, s', seg', rel', eq1⟩ := hs.replay seg hs.hop.initial
    obtain ⟨m, srcMid, srcLast, s'', seg2, done', eq2⟩ := hs.hop.sim.finished rel' done
    refine ⟨k' + m, srcTr ++ srcMid, s'', srcLast, seg'.append seg2.toAddSyncEdgeAt, done', ?_⟩
    simp only [eraseInternalEvents_append, List.append_assoc] at eq eq1 eq2 ⊢
    rw [eq1, eq2, eq]
  progress := h.progress
  diverges states events run := by
    rcases h.diverges states events run with ⟨os, oe, ⟨h0, hstep⟩, hvis⟩ |
      ⟨blocked, ⟨k, pre, t, tr, t', seg, hblk, hbeq⟩, hvis⟩
    · obtain ⟨ss, se, hs0, hss, hvis'⟩ := replay_infinite_syncAt hs os oe h0 hstep
      exact .inl ⟨ss, se, ⟨hs0, hss⟩, fun visible => (hvis' visible).trans (hvis visible)⟩
    · obtain ⟨k', srcPre, s, seg', rel', eq1⟩ := hs.replay seg hs.hop.initial
      obtain ⟨m, midTr, s', srcTr, s'', seg2, hblk', eq2⟩ := hsusp rel' hblk
      refine .inr ⟨(srcPre ++ midTr) ++ srcTr,
        ⟨k' + m, srcPre ++ midTr, s', srcTr, s'', seg'.append seg2.toAddSyncEdgeAt, hblk', rfl⟩,
        fun visible => (hvis visible).trans ?_⟩
      simp only [hbeq, eraseInternalEvents_append, List.append_assoc] at eq1 eq2 ⊢
      rw [eq1, eq2]

/-- Convenience wrapper around `flatten_relSegs` when every segment in the chain is strictly
positive (`0 < m i`), as produced by `CutSelHopSync.chain_of_boundariesCut`. -/
theorem relInfiniteRun_of_pos_chain {S : Type} {rel : S → Trace → S → Prop}
    {start : S} (s : Nat → S) (m : Nat → Nat) (y : Nat → Trace)
    (h0 : s 0 = start) (hpos : ∀ i, 0 < m i) (hseg : ∀ i, RelSeg rel (s i) (m i) (y i) (s (i + 1))) :
    ∃ (ss : Nat → S) (se : Nat → Trace),
      RelInfiniteRun rel start ss se ∧
      ∀ visible, Opt.FullPassSound.VisiblePrefix se visible ↔
        Opt.FullPassSound.VisiblePrefix y visible := by
  obtain ⟨ss, se, ⟨hs0, hstep⟩, hvis⟩ := flatten_relSegs s m y hseg (fun i => ⟨0, by simpa using hpos i⟩)
  exact ⟨ss, se, ⟨by rw [← h0]; exact hs0, hstep⟩, hvis⟩

/-- Assemble a `NativeRefinesCut` directly from finite prefix/terminal realization (`RunFactsRel`
shape), progress, and a per-infinite-run positive `RelSeg` chain (`CutSelHopSync.chain_of_boundariesCut`
shape). Leaves `Top.NativeRefines` and `Stmt.endToEndStrict` untouched. -/
theorem nativeRefinesCut_of_chain {St World : Type}
    {edge : EventState St World → Trace → EventState St World → Prop}
    {abi : EventABI St World} {native : EventState St World}
    {srcEdge : State World → Trace → State World → Prop}
    {srcEnds : State World → Trace → Final → Prop}
    {srcBlock : State World → Trace → State World → Prop}
    {start : State World}
    (hpref : ∀ trace reached, EventPath edge native trace reached →
      ∃ k events s', RelSeg srcEdge start k events s' ∧
        (eraseInternalEvents trace <+: eraseInternalEvents events ∨
         ∃ last final, srcEnds s' last final ∧
           eraseInternalEvents trace <+: eraseInternalEvents (events ++ last)))
    (hterm : ∀ trace reached last final, EventPath edge native trace reached →
      EventFinal abi reached last final →
      ∃ k before s' last', RelSeg srcEdge start k before s' ∧ srcEnds s' last' final ∧
        eraseInternalEvents (before ++ last') = eraseInternalEvents (trace ++ last))
    (hprog : ∀ trace reached, EventPath edge native trace reached →
      (∃ events next, edge reached events next) ∨ (∃ last final, EventFinal abi reached last final) ∨
        abi.failStopAt reached.cpu ∨ ∃ e, abi.envEndAt reached.cpu reached.world e)
    (hdiv : ∀ states events, NativeInfiniteRun edge native states events →
      ∃ (s : Nat → State World) (m : Nat → Nat) (y : Nat → Trace),
        s 0 = start ∧ (∀ i, 0 < m i) ∧
        (∀ i, RelSeg srcEdge (s i) (m i) (y i) (s (i + 1))) ∧
        ∀ visible, Opt.FullPassSound.VisiblePrefix y visible ↔
          Opt.FullPassSound.VisiblePrefix events visible) :
    NativeRefinesCut edge abi native srcEdge srcEnds srcBlock start where
  prefixes := hpref
  terminal := hterm
  progress := hprog
  diverges states events run := by
    obtain ⟨s, m, y, h0, hpos, hseg, hvis⟩ := hdiv states events run
    obtain ⟨ss, se, hrun, hvis'⟩ := relInfiniteRun_of_pos_chain s m y h0 hpos hseg
    exact .inl ⟨ss, se, hrun, fun visible => (hvis' visible).trans (hvis visible)⟩

end BeamcProofs.Top
