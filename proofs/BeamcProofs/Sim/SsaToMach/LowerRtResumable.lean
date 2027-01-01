/-
Resumable hops for the `lower_rt` passes that only move runtime checks (`L2`
`insert_cycle_reductions`, `L3` `rebuild_heap_checks`).

`LowerRtReductionTrace` relates a program to its check-free compaction by two stuttering
simulations of the *observed* semantics (budget normalized, runtime events erased). This file
lifts them to the raw `FullSsa.step` (`lift`), adds the stuck matching that `ResumableHop`
needs, and composes `target → compact target = compact source → source` with
`ResumableHop.trans`.

Scope notes (review of #940):
* The budget is unobservable in every row, extended rows included (`ExtBudget`), so `lift`
  holds for every program; the compaction needs only `WaitNextKept` (a kept wait row's next row is
  kept), which the reference translation (no extended rows) gives by `waitNextKept_of_reference`.
* L3 is about `LowerRtPlacement.rebuildHeapChecks` (a composition of extracted pieces), not yet
  equated with the extracted `lower_rt.rebuild_heap_checks`; `L6b` (`LOWHOP_OPEN`) owes that equation.
* The hops say nothing about preemption frequency (that is `CycleReductionsSound`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
import BeamcProofs.Refine.Stage
import BeamcProofs.Refine.SyncCommutes

namespace BeamcProofs.Sim.SsaToMach.LowerRtResumable

open Spec FullMachine FullSsa
open Opt.FullPassSound
open Opt.FullPassSound.Licm (withBudget observedResult)
open LowerRtReductionTrace (observedStep observed_budget ReferenceCode RemovesOnlyChecks layout compact
  forward backward skipped_step retained_step)
open BeamcProofs.Top (ResumableHop resumeStep)
open Opt.FullPassSound (rewriteBlock)

variable {World : Type}

theorem erase_idem (t : Trace) : eraseInternalEvents (eraseInternalEvents t) = eraseInternalEvents t := by
  simp only [eraseInternalEvents, List.filter_filter, Bool.and_self]

/-- An observed step from a normalized state is the observation of the raw step. -/
theorem observed_of_raw (runtime : Runtime World) {p : FullSsa.Program}
    (s : FullMachine.State World) :
    observedStep runtime p (withBudget s 0) = observedResult (FullSsa.step runtime p s) := by
  rw [observed_budget runtime]; rfl

/-- An observed segment from a normalized state is the observation of a raw segment. -/
theorem lift_segment (runtime : Runtime World) {q : FullSsa.Program}
    {n : Nat} {tr : Trace} {a s' : FullMachine.State World}
    (seg : Segment (observedStep runtime q) a n tr s') :
    ∀ s : FullMachine.State World, withBudget s 0 = a →
    ∃ raw s0, Segment (FullSsa.step runtime q) s n raw s0 ∧ eraseInternalEvents raw = tr ∧
      withBudget s0 0 = s' := by
  induction seg with
  | nil st => intro s h; exact ⟨[], s, .nil s, rfl, h⟩
  | cons first rest ih =>
    intro s h
    subst h
    rw [observed_of_raw runtime] at first
    cases hs : FullSsa.step runtime q s with
    | next tr1 s1 =>
      rw [hs] at first
      simp only [observedResult, TracedStep.next.injEq] at first
      obtain ⟨rfl, rfl⟩ := first
      obtain ⟨raw, s0, seg', e, w⟩ := ih s1 rfl
      exact ⟨tr1 ++ raw, s0, .cons hs seg', by rw [eraseInternalEvents_append, e], w⟩
    | done => rw [hs] at first; simp [observedResult] at first
    | blocked => rw [hs] at first; simp [observedResult] at first
    | stuck => rw [hs] at first; simp [observedResult] at first

private theorem erase_eq_of {raw out tr : Trace} (e : eraseInternalEvents raw = tr)
    (eq : eraseInternalEvents tr = eraseInternalEvents (eraseInternalEvents out)) :
    eraseInternalEvents raw = eraseInternalEvents out := by
  rw [← erase_idem raw, e, eq, erase_idem]

/-- A stuttering simulation of the observed semantics is one of the raw semantics, relating
states up to their reductions budget. -/
def lift (runtime : Runtime World) {p q : FullSsa.Program}
    (sim : StutteringSimulation (observedStep runtime p) (observedStep runtime q)) :
    StutteringSimulation (FullSsa.step runtime p) (FullSsa.step runtime q) where
  related t s := sim.related (withBudget t 0) (withBudget s 0)
  rank t s := sim.rank (withBudget t 0) (withBudget s 0)
  continuing := by
    intro t s rel out t' takes
    have obs : observedStep runtime p (withBudget t 0) =
        .next (eraseInternalEvents out) (withBudget t' 0) := by
      rw [observed_of_raw runtime, takes]; rfl
    obtain ⟨n, trace, s'', seg, rel', eq, dec⟩ := sim.continuing rel obs
    obtain ⟨raw, s0, seg0, e, w⟩ := lift_segment runtime seg s rfl
    refine ⟨n, raw, s0, seg0, ?_, erase_eq_of e eq, fun hn => ?_⟩
    · show sim.related (withBudget t' 0) (withBudget s0 0)
      rw [w]; exact rel'
    · show sim.rank (withBudget t' 0) (withBudget s0 0) < _
      rw [w]; exact dec hn
  finished := by
    intro t s rel out final takes
    have obs : observedStep runtime p (withBudget t 0) = .done (eraseInternalEvents out) final := by
      rw [observed_of_raw runtime, takes]; rfl
    obtain ⟨n, before, last, s'', seg, srcDone, eq⟩ := sim.finished rel obs
    obtain ⟨raw, s0, seg0, e, w⟩ := lift_segment runtime seg s rfl
    rw [← w, observed_of_raw runtime] at srcDone
    cases hs : FullSsa.step runtime q s0 with
    | done last0 final0 =>
      rw [hs] at srcDone
      simp only [observedResult, TracedStep.done.injEq] at srcDone
      obtain ⟨rfl, rfl⟩ := srcDone
      refine ⟨n, raw, last0, s0, seg0, hs, ?_⟩
      apply erase_eq_of (tr := before ++ eraseInternalEvents last0)
      · rw [eraseInternalEvents_append, e]
      · exact eq
    | next => rw [hs] at srcDone; simp [observedResult] at srcDone
    | blocked => rw [hs] at srcDone; simp [observedResult] at srcDone
    | stuck => rw [hs] at srcDone; simp [observedResult] at srcDone
  suspended := by
    intro t s rel out t' takes
    have obs : observedStep runtime p (withBudget t 0) =
        .blocked (eraseInternalEvents out) (withBudget t' 0) := by
      rw [observed_of_raw runtime, takes]; rfl
    obtain ⟨n, before, last, s'', s''', seg, srcBlocked, rel', eq⟩ := sim.suspended rel obs
    obtain ⟨raw, s0, seg0, e, w⟩ := lift_segment runtime seg s rfl
    rw [← w, observed_of_raw runtime] at srcBlocked
    cases hs : FullSsa.step runtime q s0 with
    | blocked last0 s3 =>
      rw [hs] at srcBlocked
      simp only [observedResult, TracedStep.blocked.injEq] at srcBlocked
      obtain ⟨rfl, rfl⟩ := srcBlocked
      refine ⟨n, raw, last0, s0, s3, seg0, hs, rel', ?_⟩
      apply erase_eq_of (tr := before ++ eraseInternalEvents last0)
      · rw [eraseInternalEvents_append, e]
      · exact eq
    | next => rw [hs] at srcBlocked; simp [observedResult] at srcBlocked
    | done => rw [hs] at srcBlocked; simp [observedResult] at srcBlocked
    | stuck => rw [hs] at srcBlocked; simp [observedResult] at srcBlocked

/-! ### The compacted program -/

private theorem compact_sub {α : Type} {x : α} :
    ∀ {keep : Nat → Bool} {l : List α}, x ∈ Compaction.compact keep l → x ∈ l := by
  intro keep l
  induction l generalizing keep with
  | nil => simp [Compaction.compact]
  | cons head tail ih =>
    intro mem
    simp only [Compaction.compact] at mem
    split at mem
    · rcases List.mem_cons.1 mem with rfl | tl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tl)
    · exact List.mem_cons_of_mem _ (ih mem)

private theorem rewrite_reference (pc : Nat → Nat) (read : Operand → Operand) {b : FullSsa.Block}
    (h : Gvn.ReferenceBlock b) : Gvn.ReferenceBlock (rewriteBlock pc read b) := by
  cases b with
  | prim _ => trivial
  | control term =>
    cases term <;> first | trivial | exact (h : False).elim
  | ext _ => exact (h : False).elim

theorem compact_reference {keep : Nat → Nat → Bool} {p : FullSsa.Program} (ref : ReferenceCode p) :
    ReferenceCode (compact keep p) := by
  intro m pc block found
  simp only [compact, Compaction.apply, List.getElem?_toArray] at found
  have mem := compact_sub (List.mem_of_getElem? found)
  rw [Array.mem_toList_iff, Array.mem_mapIdx] at mem
  obtain ⟨i, hi, rfl⟩ := mem
  exact rewrite_reference _ _ (ref m i _ (Array.getElem?_eq_getElem hi))

/-! ### Stuck matching -/

theorem forward_stuck (runtime : Runtime World) {p : FullSsa.Program}
    {keep : Nat → Nat → Bool} (wait : Compaction.WaitNextKept keep p) (safe : RemovesOnlyChecks keep p) {t c : FullMachine.State World}
    (rel : withBudget c 0 = (layout keep).state (withBudget (withBudget t 0) 0))
    (stuck : FullSsa.step runtime p t = .stuck) :
    FullSsa.step runtime (compact keep p) c = .stuck := by
  cases flag : keep t.currentModule t.frame.point.pc with
  | false =>
    have := skipped_step runtime p safe t flag
    change observedResult (FullSsa.step runtime p t) = _ at this
    rw [stuck] at this
    cases this
  | true =>
    have kept := retained_step runtime p keep wait (withBudget t 0) flag
    rw [observed_of_raw runtime, stuck] at kept
    have obs : observedStep runtime (compact keep p) (withBudget c 0) = .stuck := by
      rw [rel]; exact kept
    rw [observed_of_raw runtime] at obs
    cases h : FullSsa.step runtime (compact keep p) c <;> rw [h] at obs <;> first | rfl | cases obs

theorem backward_stuck (runtime : Runtime World) {p : FullSsa.Program}
    {keep : Nat → Nat → Bool} (wait : Compaction.WaitNextKept keep p) (safe : RemovesOnlyChecks keep p) {c s : FullMachine.State World}
    (rel : withBudget c 0 = (layout keep).state (withBudget (withBudget s 0) 0))
    (stuck : FullSsa.step runtime (compact keep p) c = .stuck) :
    ∃ n trace s', Segment (resumeStep (FullSsa.step runtime p)) s n trace s' ∧
      FullSsa.step runtime p s' = .stuck := by
  classical
  let state := withBudget s 0
  have existsKept : ∃ i, keep state.currentModule (state.frame.point.pc + i) = true :=
    ⟨(p.blocks state.currentModule).size, safe.keep_outside _ _ (Nat.le_add_left _ _)⟩
  let distance := Nat.find existsKept
  have kept := Nat.find_spec existsKept
  have before : ∀ i < distance, keep state.currentModule (state.frame.point.pc + i) = false :=
    fun i earlier => Bool.eq_false_of_not_eq_true (Nat.find_min existsKept earlier)
  obtain ⟨ready, path, _, mapped, sameModule, pc⟩ :=
    Compaction.replayOmitted (observedStep runtime p) keep
      (fun s => (layout keep).state (withBudget s 0)) (fun _ => True)
      (fun s _ skipped => ⟨_, skipped_step runtime p safe s skipped, trivial,
        Compaction.omitted_advance keep (withBudget s 0) skipped, rfl, rfl⟩)
      distance state trivial before
  obtain ⟨raw, s0, seg0, _, w⟩ := lift_segment runtime path s rfl
  have matched := retained_step runtime p keep wait (withBudget ready 0)
    (by change keep ready.currentModule ready.frame.point.pc = true
        rw [sameModule, pc]
        exact kept)
  have proj : (layout keep).state (withBudget ready 0) = withBudget c 0 := by
    rw [rel]; exact mapped
  rw [proj, observed_of_raw runtime, stuck] at matched
  rw [← w] at matched
  change TracedStep.stuck = (layout keep).result (observedStep runtime p (withBudget s0 0)) at matched
  rw [observed_of_raw runtime] at matched
  refine ⟨distance, raw, s0, seg0.resume, ?_⟩
  cases h : FullSsa.step runtime p s0 <;> rw [h] at matched <;> first | rfl | cases matched

/-! ### The hop -/

/-- Two programs whose check-free compactions coincide refine each other resumably from
corresponding entries: `target → compact target = compact source → source`. -/
noncomputable def compactHop (runtime : Runtime World) {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (sourceWait : Compaction.WaitNextKept sourceKeep source)
    (targetWait : Compaction.WaitNextKept targetKeep target)
    (sourceSafe : RemovesOnlyChecks sourceKeep source) (targetSafe : RemovesOnlyChecks targetKeep target)
    (code : compact targetKeep target = compact sourceKeep source) {s t : FullMachine.State World}
    (entry : (layout targetKeep).state (withBudget t 0) = (layout sourceKeep).state (withBudget s 0)) :
    ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t s := by
  let middle := (layout targetKeep).state (withBudget t 0)
  have fwd : ResumableHop (FullSsa.step runtime target)
      (FullSsa.step runtime (compact targetKeep target)) t middle :=
    ResumableHop.ofStuttering
      (lift runtime (forward runtime target targetKeep targetWait targetSafe))
      rfl
      (fun rel stuck => ⟨0, [], _, .nil _, forward_stuck runtime targetWait targetSafe rel stuck⟩)
  rw [code] at fwd
  have bwd : ResumableHop (FullSsa.step runtime (compact sourceKeep source))
      (FullSsa.step runtime source) middle s :=
    ResumableHop.ofStuttering
      (lift runtime (backward runtime source sourceKeep sourceWait sourceSafe))
      ⟨entry, trivial⟩
      (fun rel stuck => backward_stuck runtime sourceWait sourceSafe rel.1 stuck)
  exact ResumableHop.trans bwd fwd

private theorem withBudget_process {s : FullMachine.State World} :
    (withBudget s 0).process = { s.process with reds := 0 } := rfl

private theorem layout_state_process {keep : Nat → Nat → Bool} {s : FullMachine.State World} :
    ((layout keep).state s).process = s.process := rfl

private theorem layout_state_drain {keep : Nat → Nat → Bool} {s : FullMachine.State World}
    {pending : List (Bool × FullVal)} {w' : World} :
    (layout keep).state (BeamcProofs.Top.drainState s pending w') =
      BeamcProofs.Top.drainState ((layout keep).state s) pending w' := rfl

/-- `SyncStep`-commuting version of `compactHop`: both forward and backward relations preserve
`{ process with reds := 0 }` (up to `layout`), so draining `pending` into `world` and `mailbox`
preserves the relation directly. -/
noncomputable def compactHopSync (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (sourceWait : Compaction.WaitNextKept sourceKeep source)
    (targetWait : Compaction.WaitNextKept targetKeep target)
    (sourceSafe : RemovesOnlyChecks sourceKeep source) (targetSafe : RemovesOnlyChecks targetKeep target)
    (code : compact targetKeep target = compact sourceKeep source) {s t : FullMachine.State World}
    (entry : (layout targetKeep).state (withBudget t 0) = (layout sourceKeep).state (withBudget s 0)) :
    BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime target) (FullSsa.step runtime source) t s := by
  let middle := (layout targetKeep).state (withBudget t 0)
  have fwd : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime target) (FullSsa.step runtime (compact targetKeep target)) t middle := {
    hop := ResumableHop.ofStuttering
      (lift runtime (forward runtime target targetKeep targetWait targetSafe))
      rfl
      (fun rel stuck => ⟨0, [], _, .nil _, forward_stuck runtime targetWait targetSafe rel stuck⟩)
    sync := {
      pid_eq := fun rel => by
        have h := congrArg (fun x : FullMachine.State World => x.process.pid) rel
        simpa [withBudget_process, layout_state_process] using h.symm
      world_eq := fun rel => by
        have h := congrArg (fun x : FullMachine.State World => x.process.world) rel
        simpa [withBudget_process, layout_state_process] using h.symm
      drain := fun {t s pending w'} rel _ => by
        have h : withBudget s 0 = (layout targetKeep).state (withBudget t 0) := rel
        show withBudget (BeamcProofs.Top.drainState s pending w') 0 =
          (layout targetKeep).state (withBudget (BeamcProofs.Top.drainState t pending w') 0)
        change BeamcProofs.Top.drainState (withBudget s 0) pending w' =
          (layout targetKeep).state (BeamcProofs.Top.drainState (withBudget t 0) pending w')
        rw [layout_state_drain]
        exact congrArg (fun x => BeamcProofs.Top.drainState x pending w') h } }
  rw [code] at fwd
  have bwd : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime (compact sourceKeep source)) (FullSsa.step runtime source) middle s := {
    hop := ResumableHop.ofStuttering
      (lift runtime (backward runtime source sourceKeep sourceWait sourceSafe))
      ⟨entry, trivial⟩
      (fun rel stuck => backward_stuck runtime sourceWait sourceSafe rel.1 stuck)
    sync := {
      pid_eq := fun rel => by
        have h := congrArg (fun x : FullMachine.State World => x.process.pid) rel.1
        simpa [withBudget_process, layout_state_process] using h
      world_eq := fun rel => by
        have h := congrArg (fun x : FullMachine.State World => x.process.world) rel.1
        simpa [withBudget_process, layout_state_process] using h
      drain := fun rel _ => by
        refine ⟨?_, trivial⟩
        change BeamcProofs.Top.drainState (withBudget _ 0) _ _ =
          (layout sourceKeep).state (withBudget (BeamcProofs.Top.drainState (withBudget _ 0) _ _) 0)
        change BeamcProofs.Top.drainState (withBudget _ 0) _ _ =
          (layout sourceKeep).state (BeamcProofs.Top.drainState (withBudget _ 0) _ _)
        rw [layout_state_drain]
        exact congrArg (fun x => BeamcProofs.Top.drainState x _ _) rel.1 } }
  exact BeamcProofs.Top.ResumableHopSync.trans bwd fwd

/-- `AtSyncChainOf ErasableCheck` propagates forward into `LowerRtReductionTrace.compact`. -/
theorem atSyncChainOf_compact_fwd
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : RemovesOnlyChecks retained program)
    {m pc : Nat} (h : BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck program m pc) :
    BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck (compact retained program) m
      (Opt.FullPassSound.Compaction.position (retained m) pc) := by
  induction h with
  | @call pc blk hblk hc =>
    have hret : retained m pc = true := by
      cases hr : retained m pc with
      | true => rfl
      | false =>
        obtain ⟨blk', hblk', her⟩ := safe m pc hr
        rw [hblk'] at hblk
        cases hblk
        cases her <;> simp [BeamcProofs.Top.isSyncCallBlock] at hc
    have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hret
    rw [hblk] at hlook
    refine .call hlook ?_
    cases blk with
    | prim p => cases p with | mk op _ _ _ => cases op <;> exact hc
    | control c => cases c <;> exact hc
    | ext e => cases e <;> exact hc
  | @check pc blk hblk her _ ih =>
    cases hr : retained m pc with
    | false =>
      have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
          Opt.FullPassSound.Compaction.position (retained m) pc := by
        simp [Opt.FullPassSound.Compaction.position_next, hr]
      rwa [hpos] at ih
    | true =>
      have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
          Opt.FullPassSound.Compaction.position (retained m) pc + 1 := by
        simp [Opt.FullPassSound.Compaction.position_next, hr]
      rw [hpos] at ih
      have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hr
      rw [hblk] at hlook
      cases her with
      | reductions cost => exact .check hlook (.reductions cost) ih
      | heap words => exact .check hlook (.heap words) ih

/-- `AtSyncChainOf ErasableCheck` propagates backward from `LowerRtReductionTrace.compact`. -/
theorem atSyncChainOf_compact_bwd
    {retained : Nat → Nat → Bool} {program : FullSsa.Program}
    (safe : RemovesOnlyChecks retained program)
    {m pc : Nat}
    (h : BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck (compact retained program) m
      (Opt.FullPassSound.Compaction.position (retained m) pc)) :
    BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck program m pc := by
  have go : ∀ d pc, (program.blocks m).size - pc ≤ d →
      BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck (compact retained program) m
        (Opt.FullPassSound.Compaction.position (retained m) pc) →
      BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck program m pc := by
    intro d
    induction d with
    | zero =>
      intro pc hbd hc
      have hnone : (program.blocks m)[pc]? = none := Array.getElem?_eq_none (by omega)
      have hret : retained m pc = true := safe.keep_outside m pc (by omega)
      have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hret
      rw [hnone] at hlook
      cases hc with
      | call hblk' _ =>
        unfold compact at hblk'
        rw [hlook] at hblk'
        cases hblk'
      | check hblk' _ _ =>
        unfold compact at hblk'
        rw [hlook] at hblk'
        cases hblk'
    | succ d ih =>
      intro pc hbd hc
      cases hr : retained m pc with
      | false =>
        obtain ⟨blk, hblk, her⟩ := safe m pc hr
        have hlt : pc < (program.blocks m).size := (Array.getElem?_eq_some_iff.mp hblk).1
        have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
            Opt.FullPassSound.Compaction.position (retained m) pc := by
          simp [Opt.FullPassSound.Compaction.position_next, hr]
        exact .check hblk her (ih (pc + 1) (by omega) (hpos ▸ hc))
      | true =>
        have hpos : Opt.FullPassSound.Compaction.position (retained m) (pc + 1) =
            Opt.FullPassSound.Compaction.position (retained m) pc + 1 := by
          simp [Opt.FullPassSound.Compaction.position_next, hr]
        have hlook := Opt.FullPassSound.Compaction.apply_lookup retained (fun _ _ => id) program m pc hr
        cases hc with
        | call hblk' hcall =>
          unfold compact at hblk'
          rw [hlook] at hblk'
          cases hblk : (program.blocks m)[pc]? with
          | none => rw [hblk] at hblk'; cases hblk'
          | some blk =>
            rw [hblk] at hblk'
            have heq := Option.some.inj hblk'
            rw [← heq] at hcall
            refine .call hblk ?_
            cases blk with
            | prim p => cases p with | mk op _ _ _ => cases op <;> exact hcall
            | control c => cases c <;> exact hcall
            | ext e => cases e <;> exact hcall
        | check hblk' her' hnext =>
          unfold compact at hblk'
          rw [hlook] at hblk'
          cases hblk : (program.blocks m)[pc]? with
          | none => rw [hblk] at hblk'; cases hblk'
          | some blk =>
            rw [hblk] at hblk'
            have hlt : pc < (program.blocks m).size := (Array.getElem?_eq_some_iff.mp hblk).1
            have heq := Option.some.inj hblk'
            rw [← hpos] at hnext
            cases blk with
            | prim p =>
              cases p with
              | mk op args repl fail =>
                cases her' with
                | reductions _ => simp [Opt.FullPassSound.rewriteBlock] at heq
                | heap words =>
                  cases op <;> simp [Opt.FullPassSound.rewriteBlock] at heq
                  obtain ⟨rfl, hargs, hrepl, hfail⟩ := heq
                  have hargs' : args = [] := by simpa [List.map_eq_nil_iff] using hargs
                  have hrepl' : repl = [] := hrepl
                  have hfail' : fail = none := by simpa [Option.map_eq_none_iff] using hfail
                  cases hargs'; cases hrepl'; cases hfail'
                  exact .check hblk (.heap _) (ih (pc + 1) (by omega) hnext)
            | control c =>
              cases her' with
              | heap _ => simp [Opt.FullPassSound.rewriteBlock] at heq
              | reductions cost =>
                cases c <;> first
                  | (change FullSsa.Block.control _ = FullSsa.Block.control _ at heq; cases heq;
                     exact .check hblk (.reductions _) (ih (pc + 1) (by omega) hnext))
                  | (change FullSsa.Block.control _ = FullSsa.Block.control _ at heq; cases heq)
            | ext e =>
              cases her' <;> cases e <;> simp [Opt.FullPassSound.rewriteBlock] at heq
  exact go ((program.blocks m).size - pc) pc (Nat.le_refl _) h

/-- `compactHopSync` paired with unconditional `AtSyncChainOf ErasableCheck` preservation
(`target → compact → source`). -/
theorem compactHopSyncAt (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {source target : FullSsa.Program}
    {sourceKeep targetKeep : Nat → Nat → Bool}
    (sourceWait : Compaction.WaitNextKept sourceKeep source)
    (targetWait : Compaction.WaitNextKept targetKeep target)
    (sourceSafe : RemovesOnlyChecks sourceKeep source) (targetSafe : RemovesOnlyChecks targetKeep target)
    (code : compact targetKeep target = compact sourceKeep source) {s t : FullMachine.State World}
    (entry : (layout targetKeep).state (withBudget t 0) = (layout sourceKeep).state (withBudget s 0)) :
    ∃ low : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime target) (FullSsa.step runtime source) t s,
      ∀ {u v}, low.hop.sim.related u v →
        BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck target u.currentModule u.frame.point.pc →
        BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck source v.currentModule v.frame.point.pc := by
  have mkHop : ∀ {C : FullSsa.Program}
      (hT : compact targetKeep target = C) (hS : compact sourceKeep source = C),
      ∃ low : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
          (FullSsa.step runtime target) (FullSsa.step runtime source) t s,
        ∀ {u v}, low.hop.sim.related u v →
          BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck target u.currentModule u.frame.point.pc →
          BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck source v.currentModule v.frame.point.pc := by
    intro C hT hS
    let middle := (layout targetKeep).state (withBudget t 0)
    have fwdPair : ∃ fwd : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime target) (FullSsa.step runtime C) t middle,
        ∀ {u m}, fwd.hop.sim.related u m →
          BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck target u.currentModule u.frame.point.pc →
          BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck C m.currentModule m.frame.point.pc := by
      subst hT
      refine ⟨{
        hop := ResumableHop.ofStuttering
          (lift runtime (forward runtime target targetKeep targetWait targetSafe))
          rfl
          (fun rel stuck => ⟨0, [], _, .nil _, forward_stuck runtime targetWait targetSafe rel stuck⟩)
        sync := {
          pid_eq := fun rel => by
            have h := congrArg (fun x : FullMachine.State World => x.process.pid) rel
            simpa [withBudget_process, layout_state_process] using h.symm
          world_eq := fun rel => by
            have h := congrArg (fun x : FullMachine.State World => x.process.world) rel
            simpa [withBudget_process, layout_state_process] using h.symm
          drain := fun {t s pending w'} rel _ => by
            have h : withBudget s 0 = (layout targetKeep).state (withBudget t 0) := rel
            change BeamcProofs.Top.drainState (withBudget s 0) pending w' =
              (layout targetKeep).state (BeamcProofs.Top.drainState (withBudget t 0) pending w')
            rw [layout_state_drain]
            exact congrArg (fun x => BeamcProofs.Top.drainState x pending w') h } }, ?_⟩
      intro u m rel hu
      have h1 := atSyncChainOf_compact_fwd targetSafe hu
      have hmod1 : u.currentModule = m.currentModule := by
        have := congrArg (fun x : FullMachine.State World => x.frame.point.modAtom) rel
        simpa [withBudget, layout, Opt.FullPassSound.PcLayout.state,
          Opt.FullPassSound.PcLayout.frame, Opt.FullPassSound.PcLayout.point,
          FullMachine.State.currentModule] using this.symm
      have hpc1 : Opt.FullPassSound.Compaction.position (targetKeep u.currentModule) u.frame.point.pc =
          m.frame.point.pc := by
        have := congrArg (fun x : FullMachine.State World => x.frame.point.pc) rel
        simpa [withBudget, layout, Opt.FullPassSound.PcLayout.state,
          Opt.FullPassSound.PcLayout.frame, Opt.FullPassSound.PcLayout.point,
          FullMachine.State.currentModule] using this.symm
      rwa [hpc1, hmod1] at h1
    have bwdPair : ∃ bwd : BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
        (FullSsa.step runtime C) (FullSsa.step runtime source) middle s,
        ∀ {m v}, bwd.hop.sim.related m v →
          BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck C m.currentModule m.frame.point.pc →
          BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck source v.currentModule v.frame.point.pc := by
      subst hS
      refine ⟨{
        hop := ResumableHop.ofStuttering
          (lift runtime (backward runtime source sourceKeep sourceWait sourceSafe))
          ⟨entry, trivial⟩
          (fun rel stuck => backward_stuck runtime sourceWait sourceSafe rel.1 stuck)
        sync := {
          pid_eq := fun rel => by
            have h := congrArg (fun x : FullMachine.State World => x.process.pid) rel.1
            simpa [withBudget_process, layout_state_process] using h
          world_eq := fun rel => by
            have h := congrArg (fun x : FullMachine.State World => x.process.world) rel.1
            simpa [withBudget_process, layout_state_process] using h
          drain := fun {t s pending w'} rel _ => by
            refine ⟨?_, trivial⟩
            have h : withBudget t 0 = (layout sourceKeep).state (withBudget s 0) := rel.1
            change BeamcProofs.Top.drainState (withBudget t 0) pending w' =
              (layout sourceKeep).state (BeamcProofs.Top.drainState (withBudget s 0) pending w')
            rw [layout_state_drain]
            exact congrArg (fun x => BeamcProofs.Top.drainState x pending w') h } }, ?_⟩
      intro m v rel hm
      have hmod2 : m.currentModule = v.currentModule := by
        have := congrArg (fun x : FullMachine.State World => x.frame.point.modAtom) rel.1
        simpa [withBudget, layout, Opt.FullPassSound.PcLayout.state,
          Opt.FullPassSound.PcLayout.frame, Opt.FullPassSound.PcLayout.point,
          FullMachine.State.currentModule] using this
      have hpc2 : m.frame.point.pc =
          Opt.FullPassSound.Compaction.position (sourceKeep v.currentModule) v.frame.point.pc := by
        have := congrArg (fun x : FullMachine.State World => x.frame.point.pc) rel.1
        simpa [withBudget, layout, Opt.FullPassSound.PcLayout.state,
          Opt.FullPassSound.PcLayout.frame, Opt.FullPassSound.PcLayout.point,
          FullMachine.State.currentModule] using this
      rw [hmod2, hpc2] at hm
      exact atSyncChainOf_compact_bwd sourceSafe hm
    obtain ⟨fwd, hfwdRel⟩ := fwdPair
    obtain ⟨bwd, hbwdRel⟩ := bwdPair
    exact ⟨BeamcProofs.Top.ResumableHopSync.trans bwd fwd,
      fun {u v} ⟨⟨m, _, _⟩, hum, hmv, _⟩ hu => hbwdRel hmv.2 (hfwdRel hum.2 hu)⟩
  exact mkHop code rfl

/-! ### `insert_cycle_reductions` (L2) and `rebuild_heap_checks` (L3) -/

open Aeneas.Std BeamcCore.Opt
open Opt.Extracted
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.FullPassSound.Gvn (reference_code_shape)
open LowerRtPlacement (RuntimeCheck blockWithoutChecks functionHeader)
open LowerRtReductionLink (EntryAgreement ExternalOutside checkFilter keep_safe compact_eq_of_layout
  replacement_at)

/-- Replacing one function by a version that differs from it only in runtime checks of kind
`check` gives a resumable hop of the linked programs from corresponding entries. -/
noncomputable def erasedHop (check : RuntimeCheck) (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot output) external = some target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement check atSlot output s t) :
    ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t s :=
  compactHop runtime (LowerRtReductionTrace.waitNextKept_of_reference fun _ _ _ => reference_code_shape before)
    (LowerRtReductionTrace.waitNextKept_of_reference fun _ _ _ => reference_code_shape after)
    (keep_safe check atSlot before) (keep_safe check (replacement_at atSlot output) after)
    (compact_eq_of_layout (checkFilter check) atSlot shape outside before after) initial

/-- **L2.** The production reduction pass (`insert_cycle_reductions`) refines the function it
rewrites, resumably, in its actual linked program. -/
noncomputable def inserted_hop (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f withReds : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (inserted : BeamcCore.LowerRt.lower_rt.insert_cycle_reductions f = .ok withReds)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot withReds) external = some target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement .reductions atSlot withReds s t) :
    ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t s :=
  erasedHop .reductions runtime atSlot (LowerRtPlacement.insert_cycle_reductions_layout inserted)
    outside before after initial

/-- **L3.** The production heap-check rebuild (`rebuild_heap_checks`) refines the function it
rewrites, resumably, in its actual linked program. -/
noncomputable def rebuilt_hop (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f rebuilt : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (ran : LowerRtPlacement.rebuildHeapChecks f = .ok (.Ok rebuilt))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot rebuilt) external = some target)
    {s t : FullMachine.State World}
    (initial : EntryAgreement .heap atSlot rebuilt s t) :
    ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t s :=
  erasedHop .heap runtime atSlot (LowerRtPlacement.rebuild_heap_checks_layout ran)
    outside before after initial

/-! ### Program-level stages -/

open Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top (StageResumable SafeHop)

theorem compact_entry {keep : Nat → Nat → Bool} {P : FullSsa.Program} (call : ExportedCall) :
    call.entry (compact keep P) = (call.entry P).map (layout keep).point := by
  unfold ExportedCall.entry
  split
  · simp only [compact, Compaction.apply, PcLayout.exports, layout]
    cases P.exports call.modAtom call.funAtom call.args.length <;> rfl
  · rfl

theorem compact_signatures {keep : Nat → Nat → Bool} {P : FullSsa.Program} :
    funSignatures (compact keep P).funs = funSignatures P.funs := by
  funext m i
  simp only [funSignatures, compact, Compaction.apply, PcLayout.closures]
  cases P.funs m i <;> rfl

/-- Replacing one function by a version that differs from it only in runtime checks of kind
`check` is a resumable stage of the linked program (`StageResumable`). -/
theorem erased_stage (check : RuntimeCheck) (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f output : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (shape : functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot output) external = some target) :
    StageResumable runtime external none p (replaceFunction p slot output) := by
  have code := compact_eq_of_layout (checkFilter check) atSlot shape outside before after
  refine ⟨source, target, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_of_program before,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt_of_program after, ?_, ?_, ?_, ?_⟩
  · simpa only [compact, Compaction.apply] using congrArg FullSsa.Program.atomTable code
  · have := congrArg (fun P : FullSsa.Program => funSignatures P.funs) code
    simpa only [compact_signatures] using this
  · intro call
    have := congrArg (fun P : FullSsa.Program => (call.entry P).isSome) code
    simpa only [compact_entry, Option.isSome_map] using this
  · intro call process s t _ _ hs ht _
    have same := congrArg call.entry code
    rw [compact_entry, compact_entry, ht, hs] at same
    simp only [Option.map_some, Option.some.injEq] at same
    refine ⟨erasedHop check runtime atSlot shape outside before after ?_⟩
    exact congrArg (fun pt => State.initial pt { process with reds := 0 } call.args) same

/-- **L2** at the program level. -/
theorem inserted_stage (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f withReds : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (inserted : BeamcCore.LowerRt.lower_rt.insert_cycle_reductions f = .ok withReds)
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot withReds) external = some target) :
    StageResumable runtime external none p (replaceFunction p slot withReds) :=
  erased_stage .reductions runtime atSlot (LowerRtPlacement.insert_cycle_reductions_layout inserted)
    outside before after

/-- **L3** at the program level. -/
theorem rebuilt_stage (runtime : Runtime World)
    {p : ssa.SsaProgram} {slot : Usize} {f rebuilt : ssa.SsaFunction}
    (atSlot : p.functions.val[slot.val]? = some f)
    (ran : LowerRtPlacement.rebuildHeapChecks f = .ok (.Ok rebuilt))
    {external : Exports} (outside : ExternalOutside external f.mod_atom.val)
    {source target : FullSsa.Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (replaceFunction p slot rebuilt) external = some target) :
    StageResumable runtime external none p (replaceFunction p slot rebuilt) :=
  erased_stage .heap runtime atSlot (LowerRtPlacement.rebuild_heap_checks_layout ran)
    outside before after

end BeamcProofs.Sim.SsaToMach.LowerRtResumable
