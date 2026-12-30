import BeamcProofs.Opt.Extracted.BsmRefinement

/-!
# Front A-10: `HoistStateRel.external` Dispatch & Complete `WholeFunctionLink` Assembly

This module splits the external-function dispatch and complete 5-constructor `WholeFunctionLink`
assembly out of `BsmRefinement.lean` (keeping `BsmRefinement.lean` lean and maintaining **0 `*Cbv`**
transitive dependencies):

1. `HoistCalleeEntry` & `hoistStateRel_charged_entry`: unified call-entry transition for both
   external callees (`HoistStateRel.external`) and the optimized function `fi` (`HoistStateRel.main 0 0`),
   plus `valuesExcept_entry_regs` to discharge `toOptimized` constructively from SSA entry disjointness.
2. `HoistExternalSite` & `hoistStateRel_external_site`: complete single-step dispatch for
   `HoistStateRel.external` (normal ops, branches, calls pushing `HoistContRel.inExternal` and entering
   either `external` or `main 0 0`, `Return`/`ReturnMany` popping `HoistContRel.{inMain, inFailure, inExternal}`,
   and uncaught exceptions via `hoistContRel_handlers_empty` + `unwind_empty_handlers`).
3. `HoistFuncProjection`, `HoistMainOrFailureSite`, `HoistPredHoistedSite`: structured per-phase
   dispatchers reusing `BsmRefinement`'s `hoistStateRel_*_site` theorems (including Carbon #460 R3 P2-1's
   1-line `horigRead` forwarding in `predHoisted`).
4. `hoistStateRel_wholeFunctionLink`, `hoistStateRel_toLinked`, `hoistStateRel_refines`, and
   `hoistStateRel_semantic_refinement_ext`: complete 5-constructor `WholeFunctionLink.classify` assembly
   deriving `Refines runtime source target s₀ t₀` and wiring `semantic_refinement_ext`.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

variable {World : Type}

/-! ### 1. Unified Call Entry (`HoistCalleeEntry`) & `SameProcess` Helpers -/

private theorem charge_events_nil (slice budget cost : Nat) :
    eraseInternalEvents (charge slice budget cost).1 = [] := by
  unfold charge
  split <;> simp [yieldTrace, eraseInternalEvents]

private theorem prepend_prepend_assoc (a b : Trace) (st : TracedStep (State World)) :
    (st.prepend b).prepend a = st.prepend (a ++ b) := by
  cases st <;> simp [TracedStep.prepend, List.append_assoc]

private theorem jump_frame_info (runtime : Runtime World) (s : State World) (pc : Nat) :
    ∃ trace next, jump runtime s pc = .next trace next ∧ eraseInternalEvents trace = [] ∧
      next.frame = (s.atPc pc).frame ∧ next.stack = s.stack ∧ SameProcess next.process s.process := by
  unfold jump
  split
  · generalize chargeEq : charge runtime.sliceReds s.process.reds 1 = budget
    cases budget with
    | mk trace reds =>
      let next := ({ s with process := { s.process with reds := reds } }).atPc pc
      refine ⟨trace, next, ?_, ?_, rfl, rfl, ?_⟩
      · simp only [State.charge, chargeEq, next]
      · simpa only [chargeEq] using charge_events_nil runtime.sliceReds s.process.reds 1
      · rfl
  · exact ⟨[], s.atPc pc, rfl, rfl, rfl, rfl, rfl⟩

/-- Constructive `ValuesExcept` at function entry `b = 0, row = 0` when `before` and `after` share
the same entry parameter list `entry`, neither `edit.result` nor `edit.parameter` is an entry
parameter (automatic whenever `h ≥ 1`, as enforced by `hoist_starts`), `edit.rest` is the
`edit.result ↦ edit.parameter` alias table, and `args.length ≤ entry.length`. -/
theorem valuesExcept_entry_regs
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {entry : List ssa.ValId} {args : List FullVal}
    (hm : edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter)
    (hother : ∀ id, id ≠ edit.result → edit.rest.val[id.val]?.getD id = id)
    (hresNotIn : edit.result ∉ entry)
    (hparamNotIn : edit.parameter ∉ entry)
    (hlen : args.length ≤ entry.length) :
    ValuesExcept edit.rest (HoistExemptMain before edit) entry entry
      (fun i => args[i]?) (fun i => args[i]?) := by
  intro id _
  by_cases hid : id = edit.result
  · subst hid
    rw [hm]
    have hidxRes : entry.idxOf? edit.result = none := List.idxOf?_eq_none_iff.mpr hresNotIn
    have hidxParam : entry.idxOf? edit.parameter = none := List.idxOf?_eq_none_iff.mpr hparamNotIn
    have hgeRes : args.length ≤ CoreToFullSsa.slot entry edit.result := by
      simp only [CoreToFullSsa.slot, hidxRes]
      omega
    have hgeParam : args.length ≤ CoreToFullSsa.slot entry edit.parameter := by
      simp only [CoreToFullSsa.slot, hidxParam]
      omega
    simp only [CoreToFullSsa.operand, Operand.read, List.getElem?_eq_none hgeRes,
      List.getElem?_eq_none hgeParam]
  · rw [hother id hid]

/-- Target of any function call (from `external`, `main`, or `failureRegion`):
either an external function (entering `HoistStateRel.external` via `FrameAgreement extLayout`)
or the optimized function `fi` itself (entering `HoistStateRel.main 0 0`). -/
inductive HoistCalleeEntry {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) (sp tp : Point) (args : List FullVal) : Prop where
  | toExternal :
      FrameAgreement extLayout
        ⟨sp, fun i => args[i]?, [], none⟩
        ⟨tp, fun i => args[i]?, [], none⟩ →
      HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout sp tp args
  | toOptimized :
      (∃ entryBlk, before.blocks.val[0]? = some entryBlk) →
      h.val ≠ 0 →
      sp.modAtom = tp.modAtom →
      sp.modAtom = before.mod_atom.val →
      sp.pc = baseBefore →
      tp.pc = baseAfter →
      ValuesExcept edit.rest (HoistExemptMain before edit) beforeEntry afterEntry
        (fun i => args[i]?) (fun i => args[i]?) →
      HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout sp tp args

/-- Entering a callee frame under `HoistCalleeEntry` lands in `HoistStateRel.external` (for external
callees) or `HoistStateRel.main 0 0` (for the optimized function `fi`). -/
theorem hoistStateRel_of_calleeEntry
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {sp tp : Point} {args : List FullVal}
    {stackS stackT : List Continuation} {procS procT : Process World}
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout sp tp args)
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      stackS stackT)
    (hproc : SameProcess procS procT) :
    HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout
      ⟨⟨sp, fun i => args[i]?, [], none⟩, stackS, procS⟩
      ⟨⟨tp, fun i => args[i]?, [], none⟩, stackT, procT⟩ := by
  cases hentry with
  | toExternal hfa =>
    exact HoistStateRel.external hfa hstack hproc
  | toOptimized hblk0 hne0 hmod hmodSrc hpcS hpcT hvals =>
    obtain ⟨entryBlk, hentryAt⟩ := hblk0
    have hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout
        ⟨⟨sp, fun i => args[i]?, [], none⟩, stackS, procS⟩
        ⟨⟨tp, fun i => args[i]?, [], none⟩, stackT, procT⟩ :=
      ⟨hmod, hstack, rfl, rfl, rfl, hmodSrc⟩
    have hbounds0 : HoistRowInBounds before h edit.index 0 0 :=
      ⟨⟨entryBlk, hentryAt, Nat.zero_le _⟩, fun hEq => absurd hEq.symm hne0⟩
    refine HoistStateRel.main 0 0 hbounds0 hmeta hproc ?_ ?_ hvals
    · simpa only [CoreToFullSsa.blockPc, List.take_zero, List.foldl_nil, Nat.add_zero] using hpcS
    · simpa only [CoreToFullSsa.blockPc, List.take_zero, List.foldl_nil, Nat.not_lt_zero,
        and_false, ↓reduceIte, Nat.add_zero] using hpcT

/-- Unified charged call-entry simulation lemma for `HoistStateRel` (works for `localCall`,
`importCall`, `closureCall`, and `applyCall` from `external`, `main`, or `failureRegion`). -/
theorem hoistStateRel_charged_entry (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {sourceStep : State World → TracedStep (State World)}
    {sp tp : Point} {args : List FullVal} {sm tm : CallMode} {events : Trace}
    (hproc : SameProcess s.process t.process)
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout sp tp args)
    (hsaved : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm))
    (hleft : sourceStep s = ((enterCall (s.charge runtime 1).2 sp args sm).prepend events).prepend
      (s.charge runtime 1).1) :
    StrictMatchStep sourceStep
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (((enterCall (t.charge runtime 1).2 tp args tm).prepend events).prepend
        (t.charge runtime 1).1) := by
  let sb := charge runtime.sliceReds s.process.reds 1
  let tb := charge runtime.sliceReds t.process.reds 1
  let sn : State World := ⟨⟨sp, fun i => args[i]?, [], none⟩, callStack s sm,
    { s.process with reds := sb.2 }⟩
  let tn : State World := ⟨⟨tp, fun i => args[i]?, [], none⟩, callStack t tm,
    { t.process with reds := tb.2 }⟩
  have hsrc : sourceStep s = .next (sb.1 ++ (events ++ [])) sn := by
    cases sm <;> simpa only [enterCall, State.charge, State.advance, State.atPc,
      TracedStep.prepend, callStack, sn, sb] using hleft
  have htgt : ((enterCall (t.charge runtime 1).2 tp args tm).prepend events).prepend
      (t.charge runtime 1).1 = .next (tb.1 ++ (events ++ [])) tn := by
    cases tm <;> rfl
  rw [htgt]
  refine StrictMatchStep.of_one_step hsrc ?_ ?_
  · simp only [eraseInternalEvents_append, sb, tb, charge_events_nil, List.nil_append]
  · exact hoistStateRel_of_calleeEntry edit hentry hsaved hproc

/-- `hoistStateRel_charged_entry` from any state `s0` / `t0` with the frames and stacks of `s` / `t`
(the call's own charge, or more charges before it: `erlang:apply/2,3` unwrapping), behind any
prefixes with the same observable events. -/
theorem hoistStateRel_entry_gen (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t s0 t0 : State World}
    {sourceStep : State World → TracedStep (State World)}
    {sp tp : Point} {args : List FullVal} {sm tm : CallMode} {pre pre' : Trace}
    (hs0 : s0.frame = s.frame ∧ s0.stack = s.stack) (ht0 : t0.frame = t.frame ∧ t0.stack = t.stack)
    (hproc : SameProcess s0.process t0.process)
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout sp tp args)
    (hsaved : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm))
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : sourceStep s = (enterCall s0 sp args sm).prepend pre) :
    StrictMatchStep sourceStep
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      ((enterCall t0 tp args tm).prepend pre') := by
  have hsrc : sourceStep s = .next (pre ++ []) ⟨⟨sp, fun i => args[i]?, [], none⟩, callStack s sm, s0.process⟩ := by
    rw [hleft]
    cases sm <;> simp [enterCall, TracedStep.prepend, callStack, State.advance, State.atPc, hs0.1, hs0.2]
  have htgt : (enterCall t0 tp args tm).prepend pre' =
      .next (pre' ++ []) ⟨⟨tp, fun i => args[i]?, [], none⟩, callStack t tm, t0.process⟩ := by
    cases tm <;> simp [enterCall, TracedStep.prepend, callStack, State.advance, State.atPc, ht0.1, ht0.2]
  rw [htgt]
  refine StrictMatchStep.of_one_step hsrc (by simpa only [List.append_nil] using hpre) ?_
  exact hoistStateRel_of_calleeEntry edit hentry hsaved hproc

/-- Pushing an external continuation (`ContinuationAgreement extLayout`) onto a `HoistContRel` stack
produces `HoistContRel.inExternal` and preserves `List.Forall₂ HoistContRel`. -/
theorem hoistContRel_push_external
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World} {sm tm : CallMode}
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hcall : match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ContinuationAgreement extLayout ⟨s.advance.frame, sd, none, none⟩ ⟨t.advance.frame, td, none, none⟩
      | .keepMany sds, .keepMany tds =>
        ContinuationAgreement extLayout ⟨s.advance.frame, 0, some sds, none⟩ ⟨t.advance.frame, 0, some tds, none⟩
      | _, _ => False) :
    List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm) := by
  cases sm with
  | tail =>
    cases tm with
    | tail => exact hstack
    | keep _ => exact False.elim hcall
    | keepMany _ => exact False.elim hcall
  | keep sd =>
    cases tm with
    | tail => exact False.elim hcall
    | keep td => exact List.Forall₂.cons (.inExternal hcall) hstack
    | keepMany _ => exact False.elim hcall
  | keepMany sds =>
    cases tm with
    | tail => exact False.elim hcall
    | keep _ => exact False.elim hcall
    | keepMany tds => exact List.Forall₂.cons (.inExternal hcall) hstack

/-- Unified `callLocal` simulation helper for `HoistStateRel` (usable from `external`, `main`,
and `failureRegion`). -/
theorem hoistStateRel_callLocal_match (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {sourceStep : State World → TracedStep (State World)}
    (sourcePc targetPc : Nat) (args : List FullVal) (sm tm : CallMode)
    (hproc : SameProcess s.process t.process)
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
      ⟨s.currentModule, sourcePc⟩ ⟨t.currentModule, targetPc⟩ args)
    (hsaved : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm))
    (hsrc : sourceStep s = callLocal runtime s sourcePc args sm) :
    StrictMatchStep sourceStep
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (callLocal runtime t targetPc args tm) := by
  have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
    cases st <;> rfl
  have hleft : sourceStep s = ((enterCall (s.charge runtime 1).2
      ⟨s.currentModule, sourcePc⟩ args sm).prepend []).prepend (s.charge runtime 1).1 := by
    simpa only [callLocal, State.charge, State.currentModule, hprependNil] using hsrc
  have hmatch := hoistStateRel_charged_entry runtime edit hproc hentry hsaved hleft
  simpa only [callLocal, State.charge, State.currentModule, hprependNil] using hmatch

/-- Unified `callExt` (function export) simulation helper for `HoistStateRel`. -/
theorem hoistStateRel_callExt_function_match (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {m n sp tp : Nat} {args : List FullVal} {sm tm : CallMode}
    (hproc : SameProcess s.process t.process)
    (hsrcExp : source.exports m n args.length = .function sp)
    (htgtExp : target.exports m n args.length = .function tp)
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
      ⟨m, sp⟩ ⟨m, tp⟩ args)
    (hsaved : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm))
    (notApply : runtime.isApply m n args.length = false)
    (hsrc : step runtime source s = callExt runtime source.exports source.funs s m n args sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (callExt runtime target.exports target.funs t m n args tm) := by
  have hleft : step runtime source s =
      ((enterCall (s.charge runtime 1).2 ⟨m, sp⟩ args sm).prepend []).prepend
        (s.charge runtime 1).1 := by
    cases sm <;> simpa [callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, hsrcExp, enterCall, State.charge,
      TracedStep.prepend] using hsrc
  have hright : callExt runtime target.exports target.funs t m n args tm =
      ((enterCall (t.charge runtime 1).2 ⟨m, tp⟩ args tm).prepend []).prepend
        (t.charge runtime 1).1 := by
    cases tm <;> simp [callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, htgtExp, enterCall,
      State.charge, TracedStep.prepend]
  rw [hright]
  exact hoistStateRel_charged_entry runtime edit hproc hentry hsaved hleft

/-- Unified `callFun` (local closure) simulation helper for `HoistStateRel`. -/
theorem hoistStateRel_callFun_match (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {m i a : Nat} {args captures : List FullVal} {se te : LocalFunEntry} {sm tm : CallMode}
    (hproc : SameProcess s.process t.process)
    (harity : args.length = a)
    (hsrcFun : source.funs m i = some se)
    (htgtFun : target.funs m i = some te)
    (hss : se.signature = ⟨a, captures.length⟩)
    (hts : te.signature = ⟨a, captures.length⟩)
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
      ⟨m, se.pc⟩ ⟨m, te.pc⟩ (args ++ captures))
    (hsaved : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm))
    (hsrc : step runtime source s =
      callFun runtime source.exports source.funs s (.fn (.local m i a) captures) args sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (callFun runtime target.exports target.funs t (.fn (.local m i a) captures) args tm) := by
  let events : Trace := [.evFunCall (.local m i a) args]
  have hleft : step runtime source s =
      ((enterCall (s.charge runtime 1).2 ⟨m, se.pc⟩ (args ++ captures) sm).prepend events).prepend
        (s.charge runtime 1).1 := by
    simpa [callFun, harity, hsrcFun, hss, events] using hsrc
  have hright : callFun runtime target.exports target.funs t (.fn (.local m i a) captures) args tm =
      ((enterCall (t.charge runtime 1).2 ⟨m, te.pc⟩ (args ++ captures) tm).prepend events).prepend
        (t.charge runtime 1).1 := by
    simp [callFun, harity, htgtFun, hts, events]
  rw [hright]
  exact hoistStateRel_charged_entry runtime edit hproc hentry hsaved hleft

/-- Unified `apply` (exported function) simulation helper for `HoistStateRel`. -/
theorem hoistStateRel_apply_match (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {m n sp tp : Nat} {args : List FullVal} {sm tm : CallMode}
    (hproc : SameProcess s.process t.process)
    (hsrcExp : source.exports m n args.length = .function sp)
    (htgtExp : target.exports m n args.length = .function tp)
    (hentry : HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
      ⟨m, sp⟩ ⟨m, tp⟩ args)
    (hsaved : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      (callStack s sm) (callStack t tm))
    (notApply : runtime.isApply m n args.length = false)
    (hsrc : step runtime source s =
      apply runtime source.exports source.funs s (.atom m) (.atom n) args sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (apply runtime target.exports target.funs t (.atom m) (.atom n) args tm) := by
  let events : Trace := [.evApply m n args]
  have hleft : step runtime source s =
      ((enterCall (s.charge runtime 1).2 ⟨m, sp⟩ args sm).prepend events).prepend
        (s.charge runtime 1).1 := by
    cases sm <;> simpa [apply, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, hsrcExp, enterCall,
      State.charge, TracedStep.prepend, events] using hsrc
  have hright : apply runtime target.exports target.funs t (.atom m) (.atom n) args tm =
      ((enterCall (t.charge runtime 1).2 ⟨m, tp⟩ args tm).prepend events).prepend
        (t.charge runtime 1).1 := by
    cases tm <;> simp [apply, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, htgtExp, enterCall,
      State.charge, TracedStep.prepend, events]
  rw [hright]
  exact hoistStateRel_charged_entry runtime edit hproc hentry hsaved hleft

/-! ### 2. `HoistStateRel.external` Single-Step Dispatch (`hoistStateRel_external_site`) -/

private theorem write_many_eq_bind_ext (regs : RegFile) (destinations : List Nat)
    (values : List FullVal) : regs.writeMany destinations values =
      bindResults regs destinations values := by
  induction destinations generalizing regs values with
  | nil => cases values <;> rfl
  | cons dest rest ih =>
    cases values with
    | nil => rfl
    | cons value remaining =>
      have same := ih (regs.write dest value) remaining
      simpa only [RegFile.writeMany, bindResults, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons] using same

private theorem writeMany_eq_foldl_ext (regs : RegFile) (dsts : List Nat) (vals : List FullVal) :
    regs.writeMany dsts vals =
      if dsts.length = vals.length then
        some ((dsts.zip vals).foldl (fun r (d, v) => r.write d v) regs)
      else none :=
  write_many_eq_bind_ext regs dsts vals

/-- `hoistStateRel_external_raise_prepend_match` behind any prefixes with the same observable events. -/
private theorem hoistStateRel_external_raise_gen (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {pre pre' : Trace} {exc : Exception}
    (hframe : FrameAgreement extLayout s.frame t.frame)
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : step runtime source s = ({ s with process := procS }.raise exc).prepend pre) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (({ t with process := procT }.raise exc).prepend pre') := by
  obtain ⟨hshS, hshT⟩ := hoistContRel_handlers_empty hstack
  have hl := unwind_empty_handlers procS exc s.frame s.stack hframe.sourceHandlers hshS
  have hr := unwind_empty_handlers procT exc t.frame t.stack hframe.targetHandlers hshT
  simp only [State.raise, hl, TracedStep.prepend] at hleft
  simp only [State.raise, hr, TracedStep.prepend]
  refine ⟨[], _, s, .refl s, hleft, ?_⟩
  simp only [List.nil_append, eraseInternalEvents_append, hpre]


/-- Unified uncaught-exception raise helper (with prepended trace `events` and 1-reduction charge)
for `HoistStateRel.external`: unwinds both handler-free stacks via `hoistContRel_handlers_empty`
and `unwind_empty_handlers`. -/
private theorem hoistStateRel_external_raise_prepend_match (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {events : Trace} {exc : Exception}
    (hframe : FrameAgreement extLayout s.frame t.frame)
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hleft : step runtime source s =
      (({ s with process := procS }.raise exc).prepend events).prepend (s.charge runtime 1).1) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      ((({ t with process := procT }.raise exc).prepend events).prepend (t.charge runtime 1).1) := by
  have hpre : eraseInternalEvents ((s.charge runtime 1).1 ++ events) =
      eraseInternalEvents ((t.charge runtime 1).1 ++ events) := by
    simp only [eraseInternalEvents_append, State.charge, charge_events_nil]
  rw [prepend_prepend_assoc] at hleft
  rw [prepend_prepend_assoc]
  exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpre hleft

/-- `hoistStateRel_external_return_prepend_match` behind any prefixes with the same observable events. -/
private theorem hoistStateRel_external_return_gen (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {pre pre' : Trace} {vals : List FullVal}
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess procS procT)
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : step runtime source s =
      (returnValues { s with process := procS } vals).prepend pre) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      ((returnValues { t with process := procT } vals).prepend pre') := by
  cases hnilS : s.stack with
  | nil =>
    rw [hnilS] at hstack
    cases hnilT : t.stack with
    | nil =>
      unfold returnValues
      cases vals with
      | nil => simp [TracedStep.prepend, StrictMatchStep]
      | cons v vs =>
        cases vs with
        | nil =>
          have hdoneS : step runtime source s =
              .done (pre ++ [.evReturn v]) (.returned v) := by
            rw [hleft]; unfold returnValues; simp only [hnilS, TracedStep.prepend]
          simp only [TracedStep.prepend]
          refine ⟨[], _, s, .refl s, hdoneS, ?_⟩
          simp only [List.nil_append, eraseInternalEvents_append, hpre]
        | cons _ _ => simp [TracedStep.prepend, StrictMatchStep]
    | cons _ _ => rw [hnilT] at hstack; cases hstack
  | cons cS restS =>
    rw [hnilS] at hstack
    cases hconsT : t.stack with
    | nil => rw [hconsT] at hstack; cases hstack
    | cons cT restT =>
      rw [hconsT] at hstack
      cases hstack with
      | cons hhead htail =>
        unfold returnValues
        dsimp only
        cases hhead with
        | inMain b row dsts hbounds hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl_ext]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = vals.length
          · simp only [hlen, ↓reduceIte, TracedStep.prepend]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = vals.length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            let sn : State World := ⟨{ cS.frame with regs := rS' }, restS, procS⟩
            have hnextS : step runtime source s =
                .next (pre ++ []) sn := by
              rw [hleft]; unfold returnValues; simp only [hnilS, hdstS, writeMany_eq_foldl_ext,
                hlenS, ↓reduceIte, TracedStep.prepend, sn, rS']
            refine StrictMatchStep.of_one_step hnextS ?_ ?_
            · simp only [eraseInternalEvents_append, hpre]
            · exact HoistStateRel.main b row hbounds ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc hpcS hpcT
                (hvals.foldl_write dsts vals hpres)
          · simp only [hlen, ↓reduceIte, TracedStep.prepend, StrictMatchStep]
        | inFailure b row dsts hblkRow hreach hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl_ext]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = vals.length
          · simp only [hlen, ↓reduceIte, TracedStep.prepend]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = vals.length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            let sn : State World := ⟨{ cS.frame with regs := rS' }, restS, procS⟩
            have hnextS : step runtime source s =
                .next (pre ++ []) sn := by
              rw [hleft]; unfold returnValues; simp only [hnilS, hdstS, writeMany_eq_foldl_ext,
                hlenS, ↓reduceIte, TracedStep.prepend, sn, rS']
            refine StrictMatchStep.of_one_step hnextS ?_ ?_
            · simp only [eraseInternalEvents_append, hpre]
            · exact HoistStateRel.failureRegion b row hblkRow hreach ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc
                hpcS hpcT (hvals.foldl_write dsts vals hpres)
          · simp only [hlen, ↓reduceIte, TracedStep.prepend, StrictMatchStep]
        | inExternal hca =>
          cases hwrT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
          | none => simp [TracedStep.prepend, StrictMatchStep]
          | some rT' =>
            obtain ⟨rS', hwrS, hregs'⟩ :=
              hca.frame.regs.writeMany (extLayout.injective _ _) hca.destinations hwrT
            let sn : State World := ⟨{ cS.frame with regs := rS' }, restS, procS⟩
            have hnextS : step runtime source s =
                .next (pre ++ []) sn := by
              rw [hleft]; unfold returnValues; simp only [hnilS, hwrS, TracedStep.prepend, sn]
            simp only [TracedStep.prepend]
            refine StrictMatchStep.of_one_step hnextS ?_ ?_
            · simp only [eraseInternalEvents_append, hpre]
            · exact HoistStateRel.external
                ⟨hca.frame.location, hregs', hca.frame.sourceHandlers, hca.frame.targetHandlers,
                  hca.frame.sourceCaught, hca.frame.targetCaught⟩
                htail hproc


/-- Unified tail-return helper (with prepended trace `events` and 1-reduction charge, e.g., tail
builtins) for `HoistStateRel.external`: pops `HoistContRel.{inMain, inFailure, inExternal}` or
top-level `[]` via the same stack-pop discipline as `hoistStateRel_external_return_match`. -/
private theorem hoistStateRel_external_return_prepend_match (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {events : Trace} {vals : List FullVal}
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess procS procT)
    (hleft : step runtime source s =
      ((returnValues { s with process := procS } vals).prepend events).prepend (s.charge runtime 1).1) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (((returnValues { t with process := procT } vals).prepend events).prepend (t.charge runtime 1).1) := by
  have hpre : eraseInternalEvents ((s.charge runtime 1).1 ++ events) =
      eraseInternalEvents ((t.charge runtime 1).1 ++ events) := by
    simp only [eraseInternalEvents_append, State.charge, charge_events_nil]
  rw [prepend_prepend_assoc] at hleft
  rw [prepend_prepend_assoc]
  exact hoistStateRel_external_return_gen runtime edit hstack hproc hpre hleft
/-- Export-resolution compatibility premise for `hoistStateRel_invokeExport_match`:
covers all 3 branches of `exports m n args.length` (`.function`, `.builtin` across ALL `CallMode`s
`.tail` / `.keep` / `.keepMany [d]` / `.keepMany _`, and `.undefined`). -/
def HoistInvokeExportCompat (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) (s t : State World)
    (m n : Nat) (args : List FullVal) (sm tm : CallMode) : Prop :=
  match source.exports m n args.length, target.exports m n args.length with
  | .function sp, .function tp =>
    HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout ⟨m, sp⟩ ⟨m, tp⟩ args ∧
    (match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ContinuationAgreement extLayout ⟨s.advance.frame, sd, none, none⟩ ⟨t.advance.frame, td, none, none⟩
      | .keepMany sds, .keepMany tds =>
        ContinuationAgreement extLayout ⟨s.advance.frame, 0, some sds, none⟩ ⟨t.advance.frame, 0, some tds, none⟩
      | _, _ => False)
  | .builtin, .builtin =>
    s.currentModule = t.currentModule ∧
    (match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        extLayout.points s.advance.frame.point t.advance.frame.point ∧
        Registers (extLayout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs ∧
        extLayout.slots s.advance.frame.point t.advance.frame.point sd = some td
      | .keepMany sds, .keepMany tds =>
        match sds, tds with
        | [sd], [td] =>
          extLayout.points s.advance.frame.point t.advance.frame.point ∧
          Registers (extLayout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs ∧
          extLayout.slots s.advance.frame.point t.advance.frame.point sd = some td
        | _, [_] => False
        | _, _ => True
      | _, _ => False)
  | .undefined, .undefined => True
  | _, _ => False

/-- **Call compatibility for every key** (`APPLY-VIA-CALLFUN`, Bsm ruling B): `HoistInvokeExportCompat`
at every export key and the local-fun entries of the closure tables. A call that `erlang:apply/2,3`
unwraps resolves a key, or enters a local fun, read from run-time values; the layout gives both for
every key (`hoistProgram_callCompatAll`). -/
def HoistCallCompatAll (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) (s t : State World) (sm tm : CallMode) : Prop :=
  (∀ (m n : Nat) (args : List FullVal),
    HoistInvokeExportCompat source target edit baseBefore baseAfter beforeEntry afterEntry
      extLayout s t m n args sm tm) ∧
  (∀ (m i a : Nat) (args captures : List FullVal) (te : LocalFunEntry),
    target.funs m i = some te → te.signature = ⟨a, captures.length⟩ → args.length = a →
    ∃ se : LocalFunEntry,
      source.funs m i = some se ∧ se.signature = ⟨a, captures.length⟩ ∧
      HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
        ⟨m, se.pc⟩ ⟨m, te.pc⟩ (args ++ captures) ∧
      (match sm, tm with
        | .tail, .tail => True
        | .keep sd, .keep td =>
          ContinuationAgreement extLayout ⟨s.advance.frame, sd, none, none⟩ ⟨t.advance.frame, td, none, none⟩
        | .keepMany sds, .keepMany tds =>
          ContinuationAgreement extLayout ⟨s.advance.frame, 0, some sds, none⟩ ⟨t.advance.frame, 0, some tds, none⟩
        | _, _ => False)) ∧
  -- the converse lookup: a source lambda is a target lambda of the same signature, so a call the
  -- target cannot resolve (which raises) raises the same exception in the source (SAFEFROM C4)
  (∀ (m i : Nat) (se : LocalFunEntry), source.funs m i = some se →
    ∃ te : LocalFunEntry, target.funs m i = some te ∧ te.signature = se.signature)

/-- **`invokeResolved` from re-charged states** (`hoistStateRel_invokeExport_match`'s three export
branches): the call resolves from `s0` / `t0`, which differ from `s` / `t` only in reductions (the
call's own charge, and for `erlang:apply/2,3` the unwrapped levels' charge too), behind prefixes with
the same observable events. -/
theorem hoistStateRel_invokeResolved_gen (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World} {rs rt : Nat}
    {m n : Nat} {args : List FullVal} {sm tm : CallMode} {pre pre' : Trace}
    (hframe : FrameAgreement extLayout s.frame t.frame)
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess s.process t.process)
    (hcompat : HoistInvokeExportCompat source target edit baseBefore baseAfter beforeEntry afterEntry
      extLayout s t m n args sm tm)
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : step runtime source s =
      (invokeResolved runtime source.exports { s with process := { s.process with reds := rs } }
        m n args sm).prepend pre) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      ((invokeResolved runtime target.exports { t with process := { t.process with reds := rt } }
        m n args tm).prepend pre') := by
  have hproc0 : SameProcess { s.process with reds := rs } { t.process with reds := rt } := by
    unfold SameProcess at hproc ⊢; simpa using hproc
  unfold HoistInvokeExportCompat at hcompat
  cases hsrcExp : source.exports m n args.length <;>
    cases htgtExp : target.exports m n args.length <;>
    rw [hsrcExp, htgtExp] at hcompat
  · -- `.function sp, .function tp`
    rename_i sp tp
    obtain ⟨hentry, hcall⟩ := hcompat
    have hsaved := hoistContRel_push_external edit hstack hcall
    simp only [invokeResolved, hsrcExp] at hleft
    simp only [invokeResolved, htgtExp]
    exact hoistStateRel_entry_gen runtime edit (s0 := { s with process := { s.process with reds := rs } })
      (t0 := { t with process := { t.process with reds := rt } }) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hproc0 hentry hsaved hpre hleft
  · exact False.elim hcompat
  · exact False.elim hcompat
  · exact False.elim hcompat
  · -- `.builtin, .builtin`
    obtain ⟨hcaller, hmode⟩ := hcompat
    have hsame : { s.process with reds := 0 } = { t.process with reds := 0 } := hproc
    have hcalls := Runtime.bifCall_reds (runtime := runtime) (process := s.process)
      (other := t.process) hsame
    let res := runtime.bifCall t.process t.currentModule m n args
    let procS' : Process World := { s.process with reds := rs, world := res.2.1 }
    let procT' : Process World := { t.process with reds := rt, world := res.2.1 }
    have hmodEq : s.frame.point.modAtom = t.frame.point.modAtom := hcaller
    have hprocOut : SameProcess procS' procT' := by
      change { procS' with reds := 0 } = { procT' with reds := 0 }
      exact congrArg (fun p : Process World => { p with world := res.2.1 }) hsame
    have hleftBif : step runtime source s =
        (match res.1 with
          | .returned val =>
            match sm with
            | .tail => returnValue { s with process := procS' } val
            | .keep sd => .next [] (({ s with process := procS' }).advance.withRegs (s.frame.regs.write sd val))
            | .keepMany [sd] => .next [] (({ s with process := procS' }).advance.withRegs (s.frame.regs.write sd val))
            | .keepMany _ => .stuck
          | .raised exc => { s with process := procS' }.raise exc).prepend (pre ++ res.2.2) := by
      rw [hleft]
      dsimp only [res, procS']
      simp only [invokeResolved, hsrcExp, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule,
        hcalls, hmodEq, prepend_prepend_assoc]
      rcases runtime.bifCall t.process t.frame.point.modAtom m n args with ⟨o, w, e⟩
      cases o with
      | returned val =>
        cases sm with
        | tail => rfl
        | keep sd => rfl
        | keepMany sds =>
          cases sds with
          | nil => rfl
          | cons sd rest => cases rest <;> rfl
      | raised exc => rfl
    have hrightBif :
        (invokeResolved runtime target.exports { t with process := { t.process with reds := rt } }
          m n args tm).prepend pre' =
        (match res.1 with
          | .returned val =>
            match tm with
            | .tail => returnValue { t with process := procT' } val
            | .keep td => .next [] (({ t with process := procT' }).advance.withRegs (t.frame.regs.write td val))
            | .keepMany [td] => .next [] (({ t with process := procT' }).advance.withRegs (t.frame.regs.write td val))
            | .keepMany _ => .stuck
          | .raised exc => { t with process := procT' }.raise exc).prepend (pre' ++ res.2.2) := by
      dsimp only [res, procT']
      simp only [invokeResolved, htgtExp, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule,
        prepend_prepend_assoc]
      rcases runtime.bifCall t.process t.frame.point.modAtom m n args with ⟨o, w, e⟩
      cases o with
      | returned val =>
        cases tm with
        | tail => rfl
        | keep td => rfl
        | keepMany tds =>
          cases tds with
          | nil => rfl
          | cons td rest => cases rest <;> rfl
      | raised exc => rfl
    have hpreBif : eraseInternalEvents (pre ++ res.2.2) = eraseInternalEvents (pre' ++ res.2.2) := by
      simp only [eraseInternalEvents_append, hpre]
    rw [hrightBif]
    cases hinv : res.1 with
    | raised exc =>
      rw [hinv] at hleftBif
      exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpreBif hleftBif
    | returned val =>
      rw [hinv] at hleftBif
      cases sm with
      | tail =>
        cases tm with
        | tail => exact hoistStateRel_external_return_gen runtime edit hstack hprocOut hpreBif hleftBif
        | keep _ => exact False.elim hmode
        | keepMany _ => exact False.elim hmode
      | keep sd =>
        cases tm with
        | tail => exact False.elim hmode
        | keep td =>
          obtain ⟨hadv, hregs, hdst⟩ := hmode
          simp only [TracedStep.prepend] at hleftBif ⊢
          refine StrictMatchStep.of_one_step hleftBif ?_ ?_
          · simp only [eraseInternalEvents_append, hpreBif, List.append_nil]
          · exact HoistStateRel.external
              ⟨hadv, hregs.write (extLayout.injective _ _) hdst val,
                hframe.sourceHandlers, hframe.targetHandlers,
                hframe.sourceCaught, hframe.targetCaught⟩
              hstack hprocOut
        | keepMany _ => exact False.elim hmode
      | keepMany sds =>
        cases tm with
        | tail => exact False.elim hmode
        | keep _ => exact False.elim hmode
        | keepMany tds =>
          cases tds with
          | nil => simp [TracedStep.prepend, StrictMatchStep]
          | cons td trest =>
            cases trest with
            | cons _ _ => simp [TracedStep.prepend, StrictMatchStep]
            | nil =>
              cases sds with
              | nil => exact False.elim hmode
              | cons sd srest =>
                cases srest with
                | cons _ _ => exact False.elim hmode
                | nil =>
                  obtain ⟨hadv, hregs, hdst⟩ := hmode
                  simp only [TracedStep.prepend] at hleftBif ⊢
                  refine StrictMatchStep.of_one_step hleftBif ?_ ?_
                  · simp only [eraseInternalEvents_append, hpreBif, List.append_nil]
                  · exact HoistStateRel.external
                      ⟨hadv, hregs.write (extLayout.injective _ _) hdst val,
                        hframe.sourceHandlers, hframe.targetHandlers,
                        hframe.sourceCaught, hframe.targetCaught⟩
                      hstack hprocOut
  · exact False.elim hcompat
  · exact False.elim hcompat
  · exact False.elim hcompat
  · -- `.undefined, .undefined`
    simp only [invokeResolved, hsrcExp] at hleft
    simp only [invokeResolved, htgtExp]
    exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpre hleft

/-- **Unified `invokeExport` Simulation Lemma (`hoistStateRel_invokeExport_match`):**
Handles ALL 3 branches of `exports m n args.length` (`.function`, `.builtin` for all `CallMode`s
`.tail` / `.keep` / `.keepMany [d]` / `.keepMany _`, and `.undefined`) with arbitrary prepended
call trace `events` (`[]` for `callExt`, `[.evApply m n args]` for `apply`, `[.evFunCall ...]`
for exported-fun `callFun`). -/
theorem hoistStateRel_invokeExport_match (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {m n : Nat} {args : List FullVal} {sm tm : CallMode} {events : Trace}
    (hframe : FrameAgreement extLayout s.frame t.frame)
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess s.process t.process)
    (hcompat : HoistInvokeExportCompat source target edit baseBefore baseAfter beforeEntry afterEntry
      extLayout s t m n args sm tm)
    (hall : HoistCallCompatAll source target edit baseBefore baseAfter beforeEntry afterEntry
      extLayout s t sm tm)
    (hleft : step runtime source s =
      ((invokeExport runtime source.exports source.funs (s.charge runtime 1).2 m n args sm).prepend events).prepend
        (s.charge runtime 1).1) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (((invokeExport runtime target.exports target.funs (t.charge runtime 1).2 m n args tm).prepend events).prepend
        (t.charge runtime 1).1) := by
  have hcharge : ∀ (u : State World) (cost : Nat),
      (u.charge runtime cost).2 = { u with process := { u.process with reds := (u.charge runtime cost).2.process.reds } } := by
    intro u cost; simp [State.charge]
  have hcharge2 : ∀ (u : State World) (c1 c2 : Nat),
      ((u.charge runtime c1).2.charge runtime c2).2 =
        { u with process := { u.process with reds := ((u.charge runtime c1).2.charge runtime c2).2.process.reds } } := by
    intro u c1 c2; simp [State.charge]
  have hsilent : ∀ (u : State World) (cost : Nat), eraseInternalEvents (u.charge runtime cost).1 = [] := by
    intro u cost; simp only [State.charge, charge_events_nil]
  cases hApply : runtime.isApply m n args.length
  · rw [invokeExport_of_not_apply _ _ _ _ _ hApply, prepend_prepend_assoc, hcharge s 1] at hleft
    rw [invokeExport_of_not_apply _ _ _ _ _ hApply, prepend_prepend_assoc, hcharge t 1]
    exact hoistStateRel_invokeResolved_gen runtime edit hframe hstack hproc hcompat
      (by simp only [eraseInternalEvents_append, hsilent]) hleft
  · rw [invokeExport_of_apply _ _ _ _ _ hApply] at hleft
    rw [invokeExport_of_apply _ _ _ _ _ hApply]
    obtain ⟨hexpAll, hlocAll, hsrcAll⟩ := hall
    have hsame : { s.process with reds := 0 } = { t.process with reds := 0 } := hproc
    cases hu : unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      simp only [hu] at hleft ⊢
      simp only [prepend_prepend_assoc] at hleft ⊢
      rw [hcharge2 s 1 cost] at hleft
      rw [hcharge2 t 1 cost]
      exact hoistStateRel_invokeResolved_gen runtime edit hframe hstack hproc (hexpAll m' f' xs)
        (by simp only [eraseInternalEvents_append, hsilent]) hleft
    | raise exc evs cost =>
      simp only [hu] at hleft ⊢
      simp only [prepend_prepend_assoc] at hleft ⊢
      rw [hcharge2 s 1 cost] at hleft
      rw [hcharge2 t 1 cost]
      exact hoistStateRel_external_raise_gen runtime edit hframe hstack
        (by simp only [eraseInternalEvents_append, hsilent]) hleft
    | localFun funVal m' index arity captures xs evs cost =>
      simp only [hu] at hleft ⊢
      simp only [prepend_prepend_assoc] at hleft ⊢
      rw [hcharge2 s 1 cost] at hleft
      rw [hcharge2 t 1 cost]
      have hpre : eraseInternalEvents ((s.charge runtime 1).1 ++ (events ++
            (((s.charge runtime 1).2.charge runtime cost).1 ++ evs))) =
          eraseInternalEvents ((t.charge runtime 1).1 ++ (events ++
            (((t.charge runtime 1).2.charge runtime cost).1 ++ evs))) := by
        simp only [eraseInternalEvents_append, hsilent]
      unfold enterLocalFun at hleft ⊢
      by_cases harity : xs.length ≠ arity
      · rw [if_pos harity] at hleft
        rw [if_pos harity]
        exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpre hleft
      · rw [if_neg harity] at hleft
        rw [if_neg harity]
        have harity' : xs.length = arity := by simpa using harity
        cases htgtFun : target.funs m' index with
        | none =>
          have hsrcNone : source.funs m' index = none := by
            cases found : source.funs m' index with
            | none => rfl
            | some se =>
              obtain ⟨te, hte, _⟩ := hsrcAll m' index se found
              rw [htgtFun] at hte
              cases hte
          simp only [hsrcNone] at hleft
          exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpre hleft
        | some te =>
          by_cases hts : te.signature = ⟨arity, captures.length⟩
          · obtain ⟨se, hsrcFun, hss, hentry, hcall⟩ :=
              hlocAll m' index arity xs captures te htgtFun hts harity'
            simp only [hsrcFun, hss, htgtFun, hts, ↓reduceIte] at hleft ⊢
            have hsaved := hoistContRel_push_external edit hstack hcall
            have hproc0 : SameProcess
                { s.process with reds := ((s.charge runtime 1).2.charge runtime cost).2.process.reds }
                { t.process with reds := ((t.charge runtime 1).2.charge runtime cost).2.process.reds } := by
              unfold SameProcess; simpa using hsame
            exact hoistStateRel_entry_gen runtime edit
              (s0 := { s with process := { s.process with reds := ((s.charge runtime 1).2.charge runtime cost).2.process.reds } })
              (t0 := { t with process := { t.process with reds := ((t.charge runtime 1).2.charge runtime cost).2.process.reds } })
              ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hproc0 hentry hsaved hpre hleft
          · cases found : source.funs m' index with
            | none =>
              simp only [found] at hleft
              simp only [htgtFun, hts, ↓reduceIte]
              exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpre hleft
            | some se =>
              obtain ⟨te', hte', hsig⟩ := hsrcAll m' index se found
              rw [htgtFun] at hte'
              cases hte'
              have hss : ¬ se.signature = ⟨arity, captures.length⟩ := fun h => hts (hsig.trans h)
              simp only [found, hss, ↓reduceIte] at hleft
              simp only [htgtFun, hts, ↓reduceIte]
              exact hoistStateRel_external_raise_gen runtime edit hframe hstack hpre hleft

/-- `Return` / `ReturnMany` stack pop from an external function: pops any `HoistContRel`
(`inMain`, `inFailure`, or `inExternal`) or top-level `[]` without requiring
`s.currentModule = t.currentModule`. -/
theorem hoistStateRel_external_return_match {runtime : Runtime World} {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World} {vals : List FullVal}
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess s.process t.process)
    (hstepS : step runtime source s = returnValues s vals) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s (returnValues t vals) := by
  -- `hoistStateRel_return_match` only inspects `s.stack`/`t.stack`; handle directly so
  -- no `s.currentModule = t.currentModule` assumption is ever needed here.
  cases hnilS : s.stack with
  | nil =>
    rw [hnilS] at hstack
    cases hnilT : t.stack with
    | nil =>
      unfold returnValues
      rw [hnilT]
      cases vals with
      | nil => trivial
      | cons v vs =>
        cases vs with
        | nil =>
          have hdoneS : step runtime source s = .done [.evReturn v] (.returned v) := by
            rw [hstepS]; unfold returnValues; rw [hnilS]
          exact ⟨[], [.evReturn v], s, .refl s, hdoneS, rfl⟩
        | cons _ _ => trivial
    | cons _ _ => rw [hnilT] at hstack; cases hstack
  | cons cS restS =>
    rw [hnilS] at hstack
    cases hconsT : t.stack with
    | nil => rw [hconsT] at hstack; cases hstack
    | cons cT restT =>
      rw [hconsT] at hstack
      cases hstack with
      | cons hhead htail =>
        unfold returnValues
        rw [hconsT]; dsimp only
        cases hhead with
        | inMain b row dsts hbounds hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl_ext]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = vals.length
          · simp only [hlen, ↓reduceIte]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = vals.length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            have hnextS : step runtime source s =
                .next [] ⟨{ cS.frame with regs := rS' }, restS, s.process⟩ := by
              rw [hstepS]; unfold returnValues; rw [hnilS]; dsimp only
              rw [hdstS, writeMany_eq_foldl_ext]; simp only [hlenS, ↓reduceIte]; rfl
            refine StrictMatchStep.of_one_step hnextS rfl ?_
            exact HoistStateRel.main b row hbounds ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc hpcS hpcT
              (hvals.foldl_write dsts vals hpres)
          · simp only [hlen, ↓reduceIte]; trivial
        | inFailure b row dsts hblkRow hreach hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl_ext]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = vals.length
          · simp only [hlen, ↓reduceIte]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = vals.length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip vals).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            have hnextS : step runtime source s =
                .next [] ⟨{ cS.frame with regs := rS' }, restS, s.process⟩ := by
              rw [hstepS]; unfold returnValues; rw [hnilS]; dsimp only
              rw [hdstS, writeMany_eq_foldl_ext]; simp only [hlenS, ↓reduceIte]; rfl
            refine StrictMatchStep.of_one_step hnextS rfl ?_
            exact HoistStateRel.failureRegion b row hblkRow hreach ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc
              hpcS hpcT (hvals.foldl_write dsts vals hpres)
          · simp only [hlen, ↓reduceIte]; trivial
        | inExternal hca =>
          cases hwrT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
          | none => trivial
          | some rT' =>
            obtain ⟨rS', hwrS, hregs'⟩ :=
              hca.frame.regs.writeMany (extLayout.injective _ _) hca.destinations hwrT
            have hnextS : step runtime source s =
                .next [] ⟨{ cS.frame with regs := rS' }, restS, s.process⟩ := by
              rw [hstepS]; unfold returnValues; rw [hnilS]; dsimp only; rw [hwrS]
            refine StrictMatchStep.of_one_step hnextS rfl ?_
            exact HoistStateRel.external
              ⟨hca.frame.location, hregs', hca.frame.sourceHandlers, hca.frame.targetHandlers,
                hca.frame.sourceCaught, hca.frame.targetCaught⟩
              htail hproc

private theorem readArguments_cons_ext (regs : RegFile) (dst : Nat) (arg : Operand)
    (rest : List (Nat × Operand)) :
    InstDceFull.readArguments regs ((dst, arg) :: rest) =
      (arg.read regs).bind (fun value =>
        (InstDceFull.readArguments regs rest).map ((dst, value) :: ·)) := by
  unfold InstDceFull.readArguments
  simp only [List.mapM_cons, Option.bind_eq_bind]
  cases head : arg.read regs with
  | none => rfl
  | some value =>
    cases suffix : rest.mapM (fun (dst, arg) => (arg.read regs).map (dst, ·)) <;> rfl

private theorem edge_bindings_ext {readMap writeMap : Nat → Option Nat}
    {source target : RegFile} {left right : List (Nat × Operand)}
    (bindings : List.Forall₂ (fun a b => writeMap a.1 = some b.1 ∧
      OperandAgreement readMap a.2 b.2) left right)
    (reads : Registers readMap source target) {ys : List (Nat × FullVal)}
    (evaluated : InstDceFull.readArguments target right = some ys) :
    ∃ xs, InstDceFull.readArguments source left = some xs ∧ List.Forall₂
      (fun a b => writeMap a.1 = some b.1 ∧ a.2 = b.2) xs ys := by
  induction bindings generalizing ys with
  | nil =>
    cases Option.some.inj evaluated
    exact ⟨[], rfl, .nil⟩
  | @cons a b left right paired rest ih =>
    rcases a with ⟨sd, sa⟩
    rcases b with ⟨td, ta⟩
    obtain ⟨slot, operand⟩ := paired
    have agree := operand.read reads
    cases valueAt : ta.read target with
    | none => simp [readArguments_cons_ext, valueAt] at evaluated
    | some v =>
      cases tailAt : InstDceFull.readArguments target right with
      | none => simp [readArguments_cons_ext, valueAt, tailAt] at evaluated
      | some tail =>
        have targetRow : (td, v) :: tail = ys := by
          simpa [readArguments_cons_ext, valueAt, tailAt] using evaluated
        subst ys
        obtain ⟨xs, sourceAt, updates⟩ := ih tailAt
        refine ⟨(sd, v) :: xs, ?_, .cons ⟨slot, rfl⟩ updates⟩
        simp [readArguments_cons_ext, agree, valueAt, sourceAt]

private theorem edge_writes_agree_ext {mapping : Nat → Option Nat}
    {source target : RegFile} {xs ys : List (Nat × FullVal)}
    (updates : List.Forall₂ (fun a b => mapping a.1 = some b.1 ∧ a.2 = b.2) xs ys)
    (initial : Registers mapping source target)
    (injective : ∀ left right mapped, mapping left = some mapped →
      mapping right = some mapped → left = right) :
    Registers mapping (InstDceFull.writeArguments source xs)
      (InstDceFull.writeArguments target ys) := by
  induction updates generalizing source target with
  | nil => exact initial
  | @cons a b xs ys same _ ih =>
    rcases a with ⟨sd, sv⟩
    rcases b with ⟨td, tv⟩
    obtain ⟨slot, rfl⟩ := same
    exact ih (initial.write injective slot sv)

/-- Structured single-step site classification for `HoistStateRel.external`:
covers every external operation (normal primitives, guards, branches, reduction checks,
throws, builtins, local/closure/import/apply/reenter calls entering either `external` or
`HoistStateRel.main 0 0`, and `Return`/`ReturnMany` popping `HoistContRel.{inMain, inFailure, inExternal}`).
Every continuation/entry premise is bound directly to the actual evaluated operands (zero
unconstrained universal quantifiers). -/
inductive HoistExternalSite (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (baseBefore baseAfter : Nat) (beforeEntry afterEntry : List ssa.ValId)
    (extLayout : Relocation) (s t : State World) : Prop where
  | missing :
      CoreToFullSsa.codeAt target t = none →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | returns {sa ta : List Operand} :
      CoreToFullSsa.codeAt source s = some (.control (.retMany sa)) →
      CoreToFullSsa.codeAt target t = some (.control (.retMany ta)) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) sa ta →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | retSingle {so to_ : Operand} :
      CoreToFullSsa.codeAt source s = some (.control (.ret so)) →
      CoreToFullSsa.codeAt target t = some (.control (.ret to_)) →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) so to_ →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | reductions {sourceCost targetCost : Nat} :
      CoreToFullSsa.codeAt source s = some (.control (.checkReductions sourceCost)) →
      CoreToFullSsa.codeAt target t = some (.control (.checkReductions targetCost)) →
      extLayout.points s.advance.frame.point t.advance.frame.point →
      Registers (extLayout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | branch {sourcePc targetPc : Nat} :
      CoreToFullSsa.codeAt source s = some (.control (.branch sourcePc)) →
      CoreToFullSsa.codeAt target t = some (.control (.branch targetPc)) →
      extLayout.points (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point →
      Registers (extLayout.slots (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point)
        s.frame.regs t.frame.regs →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | conditional {sourceCond targetCond : Operand} {sy sn ty tn : Edge} {choose : Bool}
      {read : List (Nat × FullVal)} :
      CoreToFullSsa.codeAt source s = some (.control (.condBr sourceCond sy sn)) →
      CoreToFullSsa.codeAt target t = some (.control (.condBr targetCond ty tn)) →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) sourceCond targetCond →
      targetCond.read t.frame.regs = some (.bool choose) →
      (let left := if choose then sy else sn
       let right := if choose then ty else tn
       let src := (s.atPc left.target).frame.point
       let dst := (t.atPc right.target).frame.point
       InstDceFull.readArguments t.frame.regs right.arguments = some read ∧
       List.Forall₂ (fun a b => extLayout.slots src dst a.1 = some b.1 ∧
         OperandAgreement (extLayout.slots s.frame.point t.frame.point) a.2 b.2)
         left.arguments right.arguments ∧
       extLayout.points src dst ∧
       Registers (extLayout.slots src dst) s.frame.regs t.frame.regs) →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | throwException {cls : ExcClass} {sReason sStack tReason tStack : Operand} :
      CoreToFullSsa.codeAt source s = some (.control (.throwException cls sReason sStack)) →
      CoreToFullSsa.codeAt target t = some (.control (.throwException cls tReason tStack)) →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) sReason tReason →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) sStack tStack →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | localCall {sp tp : Nat} {reps : Option (List CallRep)} {sa ta : List Operand}
      {sm tm : CallMode} :
      CoreToFullSsa.codeAt source s = some (.control (localCallTerm sp reps sa sm)) →
      CoreToFullSsa.codeAt target t = some (.control (localCallTerm tp reps ta tm)) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) sa ta →
      (∀ args : List FullVal, ta.mapM (Operand.read t.frame.regs) = some args →
        HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
          ⟨s.currentModule, sp⟩ ⟨t.currentModule, tp⟩ args) →
      (match sm, tm with
        | .tail, .tail => True
        | .keep sd, .keep td =>
          ContinuationAgreement extLayout ⟨s.advance.frame, sd, none, none⟩ ⟨t.advance.frame, td, none, none⟩
        | .keepMany sds, .keepMany tds =>
          ContinuationAgreement extLayout ⟨s.advance.frame, 0, some sds, none⟩ ⟨t.advance.frame, 0, some tds, none⟩
        | _, _ => False) →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | reenterLocal {sp tp : Nat} {sa ta : List Operand} :
      CoreToFullSsa.codeAt source s = some (.control (.reenterLocal sp sa)) →
      CoreToFullSsa.codeAt target t = some (.control (.reenterLocal tp ta)) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) sa ta →
      (∀ args : List FullVal, ta.mapM (Operand.read t.frame.regs) = some args →
        HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
          ⟨s.currentModule, sp⟩ ⟨t.currentModule, tp⟩ args) →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | closureCall {sf tf : Operand} {sa ta : List Operand} {sm tm : CallMode} :
      CoreToFullSsa.codeAt source s = some (.control (.callClosure sf sa sm)) →
      CoreToFullSsa.codeAt target t = some (.control (.callClosure tf ta tm)) →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) sf tf →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) sa ta →
      (∀ (m i a : Nat) (args captures : List FullVal) (te : LocalFunEntry),
        tf.read t.frame.regs = some (.fn (.local m i a) captures) →
        ta.mapM (Operand.read t.frame.regs) = some args →
        args.length = a →
        target.funs m i = some te →
        te.signature = ⟨a, captures.length⟩ →
        ∃ se : LocalFunEntry,
          source.funs m i = some se ∧
          se.signature = ⟨a, captures.length⟩ ∧
          HoistCalleeEntry edit baseBefore baseAfter beforeEntry afterEntry extLayout
            ⟨m, se.pc⟩ ⟨m, te.pc⟩ (args ++ captures) ∧
          (match sm, tm with
            | .tail, .tail => True
            | .keep sd, .keep td =>
              ContinuationAgreement extLayout ⟨s.advance.frame, sd, none, none⟩ ⟨t.advance.frame, td, none, none⟩
            | .keepMany sds, .keepMany tds =>
              ContinuationAgreement extLayout ⟨s.advance.frame, 0, some sds, none⟩ ⟨t.advance.frame, 0, some tds, none⟩
            | _, _ => False)) →
      (∀ (m n a : Nat) (args captures : List FullVal),
        tf.read t.frame.regs = some (.fn (.exported m n a) captures) →
        ta.mapM (Operand.read t.frame.regs) = some args →
        args.length = a →
        HoistInvokeExportCompat source target edit baseBefore baseAfter beforeEntry afterEntry
          extLayout s t m n args sm tm) →
      HoistCallCompatAll source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t sm tm →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | importCall {m n : Nat} {sa ta : List Operand} {sm tm : CallMode} :
      CoreToFullSsa.codeAt source s = some (.control (.callImport m n sa sm)) →
      CoreToFullSsa.codeAt target t = some (.control (.callImport m n ta tm)) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) sa ta →
      (∀ args : List FullVal, ta.mapM (Operand.read t.frame.regs) = some args →
        HoistInvokeExportCompat source target edit baseBefore baseAfter beforeEntry afterEntry
          extLayout s t m n args sm tm) →
      HoistCallCompatAll source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t sm tm →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | applyCall {smod sfun tmod tfun : Operand} {sa ta : List Operand} {sm tm : CallMode} :
      CoreToFullSsa.codeAt source s = some (.control (.callApply smod sfun sa sm)) →
      CoreToFullSsa.codeAt target t = some (.control (.callApply tmod tfun ta tm)) →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) smod tmod →
      OperandAgreement (extLayout.slots s.frame.point t.frame.point) sfun tfun →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) sa ta →
      (∀ (m n : Nat) (args : List FullVal),
        tmod.read t.frame.regs = some (.atom m) →
        tfun.read t.frame.regs = some (.atom n) →
        ta.mapM (Operand.read t.frame.regs) = some args →
        HoistInvokeExportCompat source target edit baseBefore baseAfter beforeEntry afterEntry
          extLayout s t m n args sm tm) →
      HoistCallCompatAll source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t sm tm →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | stuck :
      step runtime target t = .stuck →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | primitive {pbS pbT : PrimBlock} {args results : List FullVal} {first last : Trace}
      {procS procT : Process World} {written : RegFile} :
      CoreToFullSsa.codeAt source s = some (.prim pbS) →
      CoreToFullSsa.codeAt target t = some (.prim pbT) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) pbS.args pbT.args →
      pbT.args.mapM (Operand.read t.frame.regs) = some args →
      pbS.op.eval runtime s.currentModule s.process args = .values results procS first →
      pbT.op.eval runtime t.currentModule t.process args = .values results procT last →
      eraseInternalEvents first = eraseInternalEvents last →
      SameProcess procS procT →
      extLayout.points s.advance.frame.point t.advance.frame.point →
      Registers (extLayout.slots s.advance.frame.point t.advance.frame.point) s.frame.regs t.frame.regs →
      List.Forall₂ (fun l r => extLayout.slots s.advance.frame.point t.advance.frame.point l = some r)
        pbS.replacements pbT.replacements →
      t.frame.regs.writeMany pbT.replacements results = some written →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | raisePrimitive {pbS pbT : PrimBlock} {args : List FullVal} {first last : Trace}
      {exc : Exception} {sp tp : Process World} :
      CoreToFullSsa.codeAt source s = some (.prim pbS) →
      CoreToFullSsa.codeAt target t = some (.prim pbT) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) pbS.args pbT.args →
      pbT.args.mapM (Operand.read t.frame.regs) = some args →
      pbS.op.eval runtime s.currentModule s.process args = .failed exc sp first →
      pbT.op.eval runtime t.currentModule t.process args = .failed exc tp last →
      pbS.failBlock = none →
      pbT.failBlock = none →
      eraseInternalEvents first = eraseInternalEvents last →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t
  | guard {pbS pbT : PrimBlock} {args : List FullVal} {first last : Trace}
      {exc : Exception} {sp tp : Process World} {sourcePc targetPc : Nat} :
      CoreToFullSsa.codeAt source s = some (.prim pbS) →
      CoreToFullSsa.codeAt target t = some (.prim pbT) →
      List.Forall₂ (OperandAgreement (extLayout.slots s.frame.point t.frame.point)) pbS.args pbT.args →
      pbT.args.mapM (Operand.read t.frame.regs) = some args →
      pbS.op.eval runtime s.currentModule s.process args = .failed exc sp first →
      pbT.op.eval runtime t.currentModule t.process args = .failed exc tp last →
      pbS.failBlock = some sourcePc →
      pbT.failBlock = some targetPc →
      eraseInternalEvents first = eraseInternalEvents last →
      SameProcess sp tp →
      extLayout.points (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point →
      Registers (extLayout.slots (s.atPc sourcePc).frame.point (t.atPc targetPc).frame.point)
        s.frame.regs t.frame.regs →
      HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry extLayout s t

/-- **Complete `HoistStateRel.external` Single-Step Discharge (`hoistStateRel_external_site`):**
Discharges every `HoistExternalSite` into `WholeFunctionSite.external`, preserving
`HoistStateRel` across external steps, calls into `fi` (`main 0 0`), external calls pushing
`HoistContRel.inExternal`, returns popping `HoistContRel.{inMain, inFailure, inExternal}`,
and uncaught exceptions via `hoistContRel_handlers_empty` + `unwind_empty_handlers`. -/
theorem hoistStateRel_external_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    (hframe : FrameAgreement extLayout s.frame t.frame)
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess s.process t.process)
    (hsite : HoistExternalSite runtime source target edit baseBefore baseAfter beforeEntry afterEntry
      extLayout s t) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s t := by
  refine WholeFunctionSite.external ?_
  cases hsite with
  | missing habsent =>
    change StrictMatchStep _ _ s (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block)
    simp only [habsent, StrictMatchStep]
  | returns hsrcCode htgtCode hops =>
    rename_i sa ta
    have hreads := read_operands hops hframe.regs
    change StrictMatchStep _ _ s (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block)
    rw [htgtCode]
    simp only [FullSsa.exec, FullSsa.execTerm]
    cases heval : ta.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some vals =>
      apply hoistStateRel_external_return_match edit hstack hproc
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, hreads, heval]
  | retSingle hsrcCode htgtCode hop =>
    rename_i so to_
    have hread := hop.read hframe.regs
    change StrictMatchStep _ _ s (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block)
    rw [htgtCode]
    simp only [FullSsa.exec, FullSsa.execTerm]
    cases heval : to_.read t.frame.regs with
    | none => trivial
    | some val =>
      change StrictMatchStep _ _ s (returnValues t [val])
      apply hoistStateRel_external_return_match edit hstack hproc
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, hread, heval, returnValue]
  | reductions hsrcCode htgtCode hadv hregs =>
    rename_i sourceCost targetCost
    let sb := charge runtime.sliceReds s.process.reds sourceCost
    let tb := charge runtime.sliceReds t.process.reds targetCost
    let sn := ({ s with process := { s.process with reds := sb.2 } }).advance
    let tn := ({ t with process := { t.process with reds := tb.2 } }).advance
    have hleft : step runtime source s = .next sb.1 sn := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, State.charge, sn, sb]
    have hright : step runtime target t = .next tb.1 tn := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, State.charge, tn, tb]
    rw [hright]
    refine StrictMatchStep.of_one_step hleft
      ((charge_events_nil _ _ _).trans (charge_events_nil _ _ _).symm)
      (HoistStateRel.external
        ⟨hadv, hregs, hframe.sourceHandlers, hframe.targetHandlers,
          hframe.sourceCaught, hframe.targetCaught⟩ hstack hproc)
  | branch hsrcCode htgtCode hland hregs =>
    rename_i sourcePc targetPc
    obtain ⟨st, sn, hsrcJump, hsrcObs, hsrcFrame, hsrcStack, hsrcProc⟩ :=
      jump_frame_info runtime s sourcePc
    obtain ⟨tt, tn, htgtJump, htgtObs, htgtFrame, htgtStack, htgtProc⟩ :=
      jump_frame_info runtime t targetPc
    have hleft : step runtime source s = .next st sn := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, hsrcJump]
    have hright : step runtime target t = .next tt tn := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, htgtJump]
    rw [hright]
    refine StrictMatchStep.of_one_step hleft
      (hsrcObs.trans htgtObs.symm) (HoistStateRel.external ?_ ?_ ?_)
    · rw [hsrcFrame, htgtFrame]
      exact ⟨hland, hregs, hframe.sourceHandlers, hframe.targetHandlers,
        hframe.sourceCaught, hframe.targetCaught⟩
    · simpa only [hsrcStack, htgtStack] using hstack
    · exact hsrcProc.trans (hproc.trans htgtProc.symm)
  | conditional hsrcCode htgtCode htest hsel hedge =>
    rename_i sourceCond targetCond sy sn_ ty tn_ choose read
    obtain ⟨hread, hpaired, hland, hregs⟩ := hedge
    let left := if choose then sy else sn_
    let right := if choose then ty else tn_
    have hsrcSel := (htest.read hframe.regs).trans hsel
    obtain ⟨xs, hleftRead, hvals⟩ := edge_bindings_ext hpaired hframe.regs hread
    have hregs' := edge_writes_agree_ext hvals hregs (extLayout.injective _ _)
    obtain ⟨st, sn, hleftJump, hleftObs, hleftFrame, hleftStack, hleftProc⟩ :=
      jump_frame_info runtime (s.withRegs (InstDceFull.writeArguments s.frame.regs xs)) left.target
    obtain ⟨tt, tn, hrightJump, hrightObs, hrightFrame, hrightStack, hrightProc⟩ :=
      jump_frame_info runtime (t.withRegs (InstDceFull.writeArguments t.frame.regs read)) right.target
    have hleftStep : step runtime source s = .next st sn := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, hsrcSel]
      change (match InstDceFull.readArguments s.frame.regs left.arguments with
        | none => TracedStep.stuck
        | some vals => jump runtime (s.withRegs (InstDceFull.writeArguments s.frame.regs vals)) left.target) = _
      rw [hleftRead]; exact hleftJump
    have hrightStep : step runtime target t = .next tt tn := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec, FullSsa.execTerm, hsel]
      change (match InstDceFull.readArguments t.frame.regs right.arguments with
        | none => TracedStep.stuck
        | some vals => jump runtime (t.withRegs (InstDceFull.writeArguments t.frame.regs vals)) right.target) = _
      rw [hread]; exact hrightJump
    rw [hrightStep]
    refine StrictMatchStep.of_one_step hleftStep
      (hleftObs.trans hrightObs.symm) (HoistStateRel.external ?_ ?_ ?_)
    · rw [hleftFrame, hrightFrame]
      exact ⟨hland, hregs', hframe.sourceHandlers, hframe.targetHandlers,
        hframe.sourceCaught, hframe.targetCaught⟩
    · simpa only [hleftStack, hrightStack, State.withRegs] using hstack
    · exact hleftProc.trans (hproc.trans hrightProc.symm)
  | throwException hsrcCode htgtCode hreasonOp hstackOp =>
    rename_i cls sReason sStack tReason tStack
    have hreasonEq := hreasonOp.read hframe.regs
    have hstackEq := hstackOp.read hframe.regs
    change StrictMatchStep _ _ s (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block)
    rw [htgtCode]
    simp only [FullSsa.exec, FullSsa.execTerm]
    cases hr : tReason.read t.frame.regs with
    | none => trivial
    | some rVal =>
      cases hst : tStack.read t.frame.regs with
      | none => trivial
      | some stVal =>
        obtain ⟨hshS, hshT⟩ := hoistContRel_handlers_empty hstack
        let exc : Exception := ⟨cls, rVal, stVal⟩
        have hleft : step runtime source s = .done [.evExit exc] (.exited exc) := by
          change (match CoreToFullSsa.codeAt source s with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime source s block) = _
          simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, hreasonEq, hstackEq, hr, hst,
            State.raise]
          exact unwind_empty_handlers s.process exc s.frame s.stack hframe.sourceHandlers hshS
        have hright : t.raise exc = .done [.evExit exc] (.exited exc) := by
          simp only [State.raise,
            unwind_empty_handlers t.process exc t.frame t.stack hframe.targetHandlers hshT]
        change StrictMatchStep _ _ s (t.raise exc)
        rw [hright]
        exact ⟨[], [.evExit exc], s, .refl s, hleft, rfl⟩
  | localCall hsrcCode htgtCode hops hentry hcall =>
    rename_i sp tp reps sa ta sm tm
    have hreads := read_operands hops hframe.regs
    have hsaved := hoistContRel_push_external edit hstack hcall
    have hleft : step runtime source s =
        FullSsa.execTerm runtime source s (localCallTerm sp reps sa sm) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec]
    have hright : step runtime target t =
        FullSsa.execTerm runtime target t (localCallTerm tp reps ta tm) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec]
    rw [hright]
    cases reps with
    | none =>
      cases heval : ta.mapM (Operand.read t.frame.regs) with
      | none => simp [localCallTerm, FullSsa.execTerm, heval, StrictMatchStep]
      | some args =>
        simp only [localCallTerm, FullSsa.execTerm, heval]
        apply hoistStateRel_callLocal_match runtime edit sp tp args sm tm hproc (hentry args heval) hsaved
        simpa only [localCallTerm, FullSsa.execTerm, hreads, heval] using hleft
    | some parameters =>
      cases heval : ta.mapM (Operand.read t.frame.regs) with
      | none => simp [localCallTerm, FullSsa.execTerm, heval, StrictMatchStep]
      | some args =>
        by_cases hacc : CallRep.acceptsAll parameters args = true
        · simp only [localCallTerm, FullSsa.execTerm, heval, hacc, ↓reduceIte]
          apply hoistStateRel_callLocal_match runtime edit sp tp args sm tm hproc (hentry args heval) hsaved
          simpa only [localCallTerm, FullSsa.execTerm, hreads, heval, hacc, ↓reduceIte] using hleft
        · simp [localCallTerm, FullSsa.execTerm, heval, hacc, StrictMatchStep]
  | reenterLocal hsrcCode htgtCode hops hentry =>
    rename_i sp tp sa ta
    have hreads := read_operands hops hframe.regs
    change StrictMatchStep _ _ s (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block)
    rw [htgtCode]
    simp only [FullSsa.exec, FullSsa.execTerm]
    cases heval : ta.mapM (Operand.read t.frame.regs) with
    | none => trivial
    | some args =>
      let sb := charge runtime.sliceReds s.process.reds 1
      let tb := charge runtime.sliceReds t.process.reds 1
      let sn : State World := ⟨⟨⟨s.currentModule, sp⟩, fun i => args[i]?, [], none⟩, s.stack,
        { s.process with reds := sb.2 }⟩
      let tn : State World := ⟨⟨⟨t.currentModule, tp⟩, fun i => args[i]?, [], none⟩, t.stack,
        { t.process with reds := tb.2 }⟩
      have hleft : step runtime source s = .next sb.1 sn := by
        change (match CoreToFullSsa.codeAt source s with
          | none => TracedStep.stuck
          | some block => FullSsa.exec runtime source s block) = _
        simp only [hsrcCode, FullSsa.exec, FullSsa.execTerm, hreads, heval, State.charge, sn, sb]
      change StrictMatchStep _ _ s (.next tb.1 tn)
      refine StrictMatchStep.of_one_step hleft
        ((charge_events_nil _ _ _).trans (charge_events_nil _ _ _).symm)
        (hoistStateRel_of_calleeEntry edit (hentry args heval) hstack hproc)
  | closureCall hsrcCode htgtCode hfunOp hops hlocal hexp hall =>
    rename_i sf tf sa ta sm tm
    have hfunEq := hfunOp.read hframe.regs
    have hargsEq := read_operands hops hframe.regs
    have hleftStep : step runtime source s =
        FullSsa.execTerm runtime source s (.callClosure sf sa sm) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec]
    have hrightStep : step runtime target t =
        FullSsa.execTerm runtime target t (.callClosure tf ta tm) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec]
    rw [hrightStep]
    cases hfunRead : tf.read t.frame.regs with
    | none => simp [FullSsa.execTerm, hfunRead, StrictMatchStep]
    | some funVal =>
      cases hargRead : ta.mapM (Operand.read t.frame.regs) with
      | none => simp [FullSsa.execTerm, hfunRead, hargRead, StrictMatchStep]
      | some args =>
        simp only [FullSsa.execTerm, hfunRead, hargRead]
        have hsrcCall : step runtime source s =
            callFun runtime source.exports source.funs s funVal args sm := by
          simpa only [FullSsa.execTerm, hfunEq, hargsEq, hfunRead, hargRead] using hleftStep
        cases funVal with
        | fn targetFun captures =>
          cases targetFun with
          | «local» m i a =>
            by_cases harity : args.length = a
            · cases htgtFun : target.funs m i with
              | none =>
                have hsrcNone : source.funs m i = none := by
                  cases found : source.funs m i with
                  | none => rfl
                  | some se =>
                    obtain ⟨te, hte, _⟩ := hall.2.2 m i se found
                    rw [htgtFun] at hte
                    cases hte
                simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, hsrcNone] at hsrcCall
                simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, htgtFun]
                exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack hsrcCall
              | some te =>
                by_cases hts : te.signature = ⟨a, captures.length⟩
                · obtain ⟨se, hsrcFun, hss, hentry, hcall⟩ :=
                    hlocal m i a args captures te hfunRead hargRead harity htgtFun hts
                  have hsaved := hoistContRel_push_external edit hstack hcall
                  exact hoistStateRel_callFun_match runtime edit hproc harity hsrcFun htgtFun
                    hss hts hentry hsaved hsrcCall
                · cases found : source.funs m i with
                  | none =>
                    simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, found] at hsrcCall
                    simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, htgtFun, hts]
                    exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack hsrcCall
                  | some se =>
                    obtain ⟨te', hte', hsig⟩ := hall.2.2 m i se found
                    rw [htgtFun] at hte'
                    cases hte'
                    have hss : ¬ se.signature = ⟨a, captures.length⟩ := fun h => hts (hsig.trans h)
                    simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, found, hss] at hsrcCall
                    simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, htgtFun, hts]
                    exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack hsrcCall
            · simp only [callFun, harity, ne_eq, not_false_eq_true, ↓reduceIte] at hsrcCall ⊢
              exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack hsrcCall
          | exported m n a =>
            by_cases harity : args.length = a
            · simp only [callFun, harity, ↓reduceIte] at hsrcCall ⊢
              exact hoistStateRel_invokeExport_match runtime edit hframe hstack hproc
                (hexp m n a args captures hfunRead hargRead harity) hall hsrcCall
            · simp only [callFun, harity, ↓reduceIte] at hsrcCall ⊢
              exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack hsrcCall
          | legacy _ =>
            simp only [callFun] at hsrcCall ⊢
            exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack hsrcCall
        | _ =>
          have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
            cases st <;> rfl
          simp only [callFun] at hsrcCall ⊢
          rw [← hprependNil ((t.charge runtime 1).2.raise _)]
          exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack
            (by simpa only [hprependNil, State.charge] using hsrcCall)
  | importCall hsrcCode htgtCode hops hcompat hall =>
    rename_i m n sa ta sm tm
    have hargsEq := read_operands hops hframe.regs
    have hleftStep : step runtime source s =
        FullSsa.execTerm runtime source s (.callImport m n sa sm) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec]
    have hrightStep : step runtime target t =
        FullSsa.execTerm runtime target t (.callImport m n ta tm) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec]
    rw [hrightStep]
    cases hargRead : ta.mapM (Operand.read t.frame.regs) with
    | none => simp [FullSsa.execTerm, hargRead, StrictMatchStep]
    | some args =>
      have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
        cases st <;> rfl
      simp only [FullSsa.execTerm, hargRead, callExt]
      rw [← hprependNil (invokeExport runtime target.exports target.funs (t.charge runtime 1).2 m n args tm)]
      exact hoistStateRel_invokeExport_match runtime edit hframe hstack hproc
        (hcompat args hargRead) hall
        (by simpa only [FullSsa.execTerm, hargsEq, hargRead, callExt, hprependNil] using hleftStep)
  | applyCall hsrcCode htgtCode hmodOp hfunOp hops hcompat hall =>
    rename_i smod sfun tmod tfun sa ta sm tm
    have hmodEq := hmodOp.read hframe.regs
    have hfunEq := hfunOp.read hframe.regs
    have hargsEq := read_operands hops hframe.regs
    have hleftStep : step runtime source s =
        FullSsa.execTerm runtime source s (.callApply smod sfun sa sm) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec]
    have hrightStep : step runtime target t =
        FullSsa.execTerm runtime target t (.callApply tmod tfun ta tm) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec]
    rw [hrightStep]
    cases hmodRead : tmod.read t.frame.regs with
    | none => simp [FullSsa.execTerm, hmodRead, StrictMatchStep]
    | some modVal =>
      cases hfunRead : tfun.read t.frame.regs with
      | none => simp [FullSsa.execTerm, hmodRead, hfunRead, StrictMatchStep]
      | some funVal =>
        cases hargRead : ta.mapM (Operand.read t.frame.regs) with
        | none => simp [FullSsa.execTerm, hmodRead, hfunRead, hargRead, StrictMatchStep]
        | some args =>
          have hsrcApply : step runtime source s =
              apply runtime source.exports source.funs s modVal funVal args sm := by
            simpa only [FullSsa.execTerm, hmodEq, hfunEq, hargsEq, hmodRead, hfunRead, hargRead]
              using hleftStep
          simp only [FullSsa.execTerm, hmodRead, hfunRead, hargRead]
          have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
            cases st <;> rfl
          cases modVal with
          | atom m =>
            cases funVal with
            | atom n =>
              simp only [apply] at hsrcApply ⊢
              exact hoistStateRel_invokeExport_match runtime edit hframe hstack hproc
                (hcompat m n args hmodRead hfunRead hargRead) hall hsrcApply
            | _ =>
              simp only [apply] at hsrcApply ⊢
              rw [← hprependNil ((t.charge runtime 1).2.raise badarg)]
              exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack
                (by simpa only [hprependNil, State.charge] using hsrcApply)
          | _ =>
            simp only [apply] at hsrcApply ⊢
            rw [← hprependNil ((t.charge runtime 1).2.raise badarg)]
            exact hoistStateRel_external_raise_prepend_match runtime edit hframe hstack
              (by simpa only [hprependNil, State.charge] using hsrcApply)
  | stuck hstuck =>
    rw [hstuck]; trivial
  | primitive hsrcCode htgtCode hops hread hsrcEval htgtEval hobs hproc' hadv hregs hdsts hwrT =>
    rename_i pbS pbT args results first last procS procT written
    have hsrcRead := (read_operands hops hframe.regs).trans hread
    obtain ⟨rS, hwrS, hregs'⟩ := hregs.writeMany (extLayout.injective _ _) hdsts hwrT
    rw [write_many_eq_bind_ext] at hwrT hwrS
    let sn := ({ s with process := procS }).advance.withRegs rS
    let tn := ({ t with process := procT }).advance.withRegs written
    have hleft : step runtime source s = .next first sn := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, execPrim, hsrcRead, hsrcEval, hwrS, sn]
    have hright : step runtime target t = .next last tn := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec, execPrim, hread, htgtEval, hwrT, tn]
    rw [hright]
    refine StrictMatchStep.of_one_step hleft hobs
      (HoistStateRel.external
        ⟨hadv, hregs', hframe.sourceHandlers, hframe.targetHandlers,
          hframe.sourceCaught, hframe.targetCaught⟩ hstack hproc')
  | raisePrimitive hsrcCode htgtCode hops hread hsrcEval htgtEval hnoS hnoT hobs =>
    rename_i pbS pbT args first last exc sp tp
    have hsrcRead := (read_operands hops hframe.regs).trans hread
    obtain ⟨hshS, hshT⟩ := hoistContRel_handlers_empty hstack
    have hleft : step runtime source s = .done (first ++ [.evExit exc]) (.exited exc) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, execPrim, hsrcRead, hsrcEval, hnoS, State.raise,
        unwind_empty_handlers sp exc s.frame s.stack hframe.sourceHandlers hshS, TracedStep.prepend]
    have hright : step runtime target t = .done (last ++ [.evExit exc]) (.exited exc) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec, execPrim, hread, htgtEval, hnoT, State.raise,
        unwind_empty_handlers tp exc t.frame t.stack hframe.targetHandlers hshT, TracedStep.prepend]
    rw [hright]
    refine ⟨[], first ++ [.evExit exc], s, .refl s, hleft, ?_⟩
    simp only [List.nil_append, eraseInternalEvents_append, hobs]
  | guard hsrcCode htgtCode hops hread hsrcEval htgtEval hsrcEdge htgtEdge hobs hproc' hland hregs =>
    rename_i pbS pbT args first last exc sp tp sourcePc targetPc
    have hsrcRead := (read_operands hops hframe.regs).trans hread
    obtain ⟨st, sn, hsrcJump, hsrcObs, hsrcFrame, hsrcStack, hsrcProc⟩ :=
      jump_frame_info runtime { s with process := sp } sourcePc
    obtain ⟨tt, tn, htgtJump, htgtObs, htgtFrame, htgtStack, htgtProc⟩ :=
      jump_frame_info runtime { t with process := tp } targetPc
    have hleft : step runtime source s = .next (first ++ st) sn := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [hsrcCode, FullSsa.exec, execPrim, hsrcRead, hsrcEval, hsrcEdge,
        hsrcJump, TracedStep.prepend]
    have hright : step runtime target t = .next (last ++ tt) tn := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [htgtCode, FullSsa.exec, execPrim, hread, htgtEval, htgtEdge,
        htgtJump, TracedStep.prepend]
    rw [hright]
    refine StrictMatchStep.of_one_step hleft
      (by simp only [eraseInternalEvents_append, hsrcObs, htgtObs, hobs])
      (HoistStateRel.external ?_ ?_ (hsrcProc.trans (hproc'.trans htgtProc.symm)))
    · rw [hsrcFrame, htgtFrame]
      exact ⟨hland, hregs, hframe.sourceHandlers, hframe.targetHandlers,
        hframe.sourceCaught, hframe.targetCaught⟩
    · simpa only [hsrcStack, htgtStack] using hstack

/-! ### 3. Static Projection Bundle & Phase Dispatchers (`main`, `failureRegion`, `predHoisted`) -/

/-- Static per-function projection facts for a single `Hoist` edit on function `fi`:
bundles `CoreToFullSsa.function`, placement at `modAtom`, entry blocks, failure-block shape,
value-type monotonicity, literal agreement, and block-parameter preservation. -/
structure HoistFuncProjection (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) where
  modAtom : Nat
  modAtomEq : modAtom = before.mod_atom.val := by rfl
  baseBefore : Nat
  baseAfter : Nat
  localBefore : ssa.FuncId → Option Nat
  localAfter : ssa.FuncId → Option Nat
  linkBefore : CoreToFullSsa.Link
  linkAfter : CoreToFullSsa.Link
  arrS : Array Block
  arrT : Array Block
  entryBlkS : ssa.SsaBlock
  entryBlkT : ssa.SsaBlock
  failBlk : ssa.SsaBlock
  funcS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS
  funcT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT
  placedS : ∀ off (hoff : off < arrS.size),
    (source.blocks modAtom)[baseBefore + off]? = some (arrS[off]'hoff)
  placedT : ∀ off (hoff : off < arrT.size),
    (target.blocks modAtom)[baseAfter + off]? = some (arrT[off]'hoff)
  entryS : before.blocks.val.head? = some entryBlkS
  entryT : after.blocks.val.head? = some entryBlkT
  failBlkAt : before.blocks.val[edit.fail.val]? = some failBlk
  failNoParams : failBlk.params.val = []
  mapRes : edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter
  valTypesMono : ∀ (v : ssa.ValId) ty,
    before.val_types.val[v.val]? = some ty → after.val_types.val[v.val]? = some ty
  literalEq : ∀ id, linkAfter.literal id = linkBefore.literal id
  blkParamsEq : ∀ (dst : ssa.BlockId) (dstBlkS : ssa.SsaBlock),
    before.blocks.val[dst.val]? = some dstBlkS →
    ∃ dstBlkT, after.blocks.val[dst.val]? = some dstBlkT ∧ dstBlkT.params = dstBlkS.params
  headerPrefixInstrEq : ∀ k < edit.index.val,
    edit.insertedHeader.instrs.val[k]? = edit.block.instrs.val[k]?

/-- Structured single-step site classification for `HoistStateRel.main` (`inFail = false`) and
`HoistStateRel.failureRegion` (`inFail = true`). Every case delegates directly to the audited
`BsmRefinement.hoistStateRel_*_site` dispatchers (zero unconstrained continuation variables). -/
inductive HoistMainOrFailureSite (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (proj : HoistFuncProjection source target edit)
    (extLayout : Relocation) (inFail : Bool) (b : Usize) (row : Nat) (s t : State World) : Prop where
  | inserted {origVal : FullVal} {addr : Nat} {proc : Process World}
      (insRow : InsertedAt target t edit) :
      insRow.pred.val = b.val →
      insRow.emitted.original.instrs.val.length = row →
      insRow.start.base = proj.baseAfter →
      insRow.start.entry = proj.entryBlkT.params.val →
      (b.val = h.val → ¬ edit.index.val < row) →
      insRow.start.input.read t.frame.regs = some origVal →
      (CoreToFullSsa.operand proj.entryBlkS.params.val insRow.input).read s.frame.regs = some origVal →
      (∀ id, ¬ HoistExemptBy before edit inFail id →
        edit.rest.val[id.val]?.getD id ≠ insRow.emitted.fresh) →
      Started t.process origVal addr proc →
      HoistPredHoistedInfo edit inFail b.val row insRow.input insRow.emitted.fresh →
      ¬ Nonempty (InsertedAt target (startState t insRow.start.dstSlot addr proc) edit) →
      HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t
  | failed {atHeader : State World} {costs : List Nat} {input : FullVal}
      (old : StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail)
      (insRow : InsertedAt target t edit) :
      Segment runtime source s costs atHeader →
      old.input.read atHeader.frame.regs = some input →
      insRow.start.input.read t.frame.regs = some input →
      RejectsStart atHeader.process input →
      SameProcess atHeader.process t.process →
      HoistFrameMeta edit proj.baseBefore proj.baseAfter
        proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout atHeader t →
      ValuesExcept edit.rest (HoistExemptFailure before edit)
        proj.entryBlkS.params.val proj.entryBlkT.params.val atHeader.frame.regs t.frame.regs →
      old.base = proj.baseBefore →
      insRow.start.base = proj.baseAfter →
      (UScalar.cast .Usize edit.fail : Usize).val = edit.fail.val →
      HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t
  | retainedPrim {blkS blkT : ssa.SsaBlock} {ins ins' : ssa.SsaInstr}
      {us : Specret.Values} {pbS pbT : PrimBlock} :
      (inFail = true → b.val ≠ h.val) →
      before.blocks.val[b.val]? = some blkS →
      after.blocks.val[b.val]? = some blkT →
      (hrowS : row < blkS.instrs.val.length) →
      (hrowT : (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) < blkT.instrs.val.length) →
      blkS.instrs.val[row]'hrowS = ins →
      blkT.instrs.val[if b.val = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT = ins' →
      (b.val = h.val → edit.index.val < row) →
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.instr_subst_uses ins edit.rest = ok ins' →
      CoreToFullSsa.instr before proj.baseBefore proj.entryBlkS.params.val ins proj.linkBefore = some (.prim pbS) →
      CoreToFullSsa.instr after proj.baseAfter proj.entryBlkT.params.val ins' proj.linkAfter = some (.prim pbT) →
      pbS.op = pbT.op →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u) →
      (∀ dsts : List ssa.ValId,
        pbS.replacements = dsts.map (CoreToFullSsa.slot proj.entryBlkS.params.val) →
        pbT.replacements = dsts.map (CoreToFullSsa.slot proj.entryBlkT.params.val) →
        ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d) →
      (match pbS.failBlock, pbT.failBlock with
        | some pS, some pT =>
          ∃ (fb : Usize),
            (∃ failBlk, before.blocks.val[fb.val]? = some failBlk) ∧
            fb.val ≠ h.val ∧
            (inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) fb) ∧
            pS = CoreToFullSsa.blockPc before proj.baseBefore fb.val ∧
            pT = CoreToFullSsa.blockPc after proj.baseAfter fb.val
        | none, none => True
        | _, _ => False) →
      HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t
  | retainedControl {blkS blkT : ssa.SsaBlock} {ins ins' : ssa.SsaInstr}
      {us : Specret.Values} {ctS ctT : Term} :
      before.blocks.val[b.val]? = some blkS →
      after.blocks.val[b.val]? = some blkT →
      (hrowS : row < blkS.instrs.val.length) →
      (hrowT : (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) < blkT.instrs.val.length) →
      blkS.instrs.val[row]'hrowS = ins →
      blkT.instrs.val[if b.val = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT = ins' →
      (b.val = h.val → edit.index.val < row) →
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.instr_subst_uses ins edit.rest = ok ins' →
      CoreToFullSsa.instr before proj.baseBefore proj.entryBlkS.params.val ins proj.linkBefore = some (.control ctS) →
      CoreToFullSsa.instr after proj.baseAfter proj.entryBlkT.params.val ins' proj.linkAfter = some (.control ctT) →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u) →
      (∀ dsts callee args s1,
        ins = .CallDirect dsts callee args none →
        ins' = .CallDirect dsts callee { slice := s1 } none →
        DirectCallKeepManyCompat proj.entryBlkS.params.val proj.entryBlkT.params.val
          dsts.val args.val s1.val ctS ctT) →
      ControlInstrContinuations runtime source target
        proj.entryBlkS.params.val proj.entryBlkT.params.val ins ctS ctT
        (HoistStateRel edit proj.baseBefore proj.baseAfter
          proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout) s t →
      HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t
  | retainedTerm {blkS blkT : ssa.SsaBlock} {tm' : ssa.SsaTerm}
      {us : Specret.Values} {ftS ftT : Term} :
      before.blocks.val[b.val]? = some blkS →
      after.blocks.val[b.val]? = some blkT →
      row = blkS.instrs.val.length →
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) = blkT.instrs.val.length →
      blkT.term = tm' →
      opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.term_subst_uses blkS.term edit.rest = ok tm' →
      CoreToFullSsa.term before proj.baseBefore proj.entryBlkS.params.val proj.localBefore blkS.term proj.linkBefore = some ftS →
      CoreToFullSsa.term after proj.baseAfter proj.entryBlkT.params.val proj.localAfter tm' proj.linkAfter = some ftT →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u) →
      (Operand.param 0).read s.frame.regs = (Operand.param 0).read t.frame.regs →
      (∀ callee args s1,
        blkS.term = .TailCallDirect callee args →
        tm' = .TailCallDirect callee { slice := s1 } →
        DirectCallCompat proj.entryBlkS.params.val proj.entryBlkT.params.val args.val s1.val ftS ftT) →
      (∀ (dst : ssa.BlockId) (args : List ssa.ValId) (dstBlkS : ssa.SsaBlock) (vals : List FullVal),
        TermJumpEdge blkS.term dst args →
        before.blocks.val[dst.val]? = some dstBlkS →
        (hlen : vals.length = dstBlkS.params.val.length) →
        (args.map (CoreToFullSsa.operand proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) = some vals →
        (inFail = true → (UScalar.cast .Usize dst : Usize) ≠ h →
          ∃ succ, opt.cfg.block_succs before b = ok succ ∧ dst ∈ succ.val) ∧
        (UScalar.cast .Usize dst : Usize).val = dst.val ∧
        (dst.val ≠ h.val →
          ∀ d ∈ dstBlkS.params.val, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d) ∧
        (dst.val = h.val →
          ∃ (addr : Nat) (hpidx : edit.position.val < dstBlkS.params.val.length),
            dstBlkS.params = edit.block.params ∧
            s.process.heap[addr]?.isSome = true ∧
            dstBlkS.params.val[edit.position.val]'hpidx = edit.parameter ∧
            (∀ j (hj : j < dstBlkS.params.val.length), edit.position.val < j →
              dstBlkS.params.val[j]'hj ≠ edit.parameter) ∧
            (∀ j (hj : j < dstBlkS.params.val.length), j ≠ edit.position.val →
              dstBlkS.params.val[j]'hj ≠ edit.parameter →
              TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (dstBlkS.params.val[j]'hj)) ∧
            (∀ id, ¬ HoistExemptPrefix before edit id → edit.rest.val[id.val]?.getD id ≠ edit.parameter) ∧
            vals[edit.position.val]'(hlen.symm ▸ hpidx) = .matchCtx addr)) →
      (∀ (pcS pcT : Nat) (vals : List FullVal),
        ((∃ argsS argsT, ftS = .callDirect pcS argsS .tail ∧ ftT = .callDirect pcT argsT .tail) ∨
         (∃ params argsS argsT, ftS = .callWorker pcS params argsS .tail ∧ ftT = .callWorker pcT params argsT .tail)) →
        step runtime source s = callLocal runtime s pcS vals .tail →
        StrictMatchStep (step runtime source)
          (HoistStateRel edit proj.baseBefore proj.baseAfter
            proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout)
          s (callLocal runtime t pcT vals .tail)) →
      (∀ (modAtom funAtom : Nat) (vals : List FullVal),
        step runtime source s = callExt runtime source.exports source.funs s modAtom funAtom vals .tail →
        StrictMatchStep (step runtime source)
          (HoistStateRel edit proj.baseBefore proj.baseAfter
            proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout)
          s (callExt runtime target.exports target.funs t modAtom funAtom vals .tail)) →
      (∀ (fv : FullVal) (vals : List FullVal),
        step runtime source s = callFun runtime source.exports source.funs s fv vals .tail →
        StrictMatchStep (step runtime source)
          (HoistStateRel edit proj.baseBefore proj.baseAfter
            proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout)
          s (callFun runtime target.exports target.funs t fv vals .tail)) →
      (∀ (mv fv : FullVal) (vals : List FullVal),
        step runtime source s = apply runtime source.exports source.funs s mv fv vals .tail →
        StrictMatchStep (step runtime source)
          (HoistStateRel edit proj.baseBefore proj.baseAfter
            proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout)
          s (apply runtime target.exports target.funs t mv fv vals .tail)) →
      HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t
  | stuck :
      step runtime target t = .stuck →
      HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t

/-- Discharges `HoistMainOrFailureSite` directly into `WholeFunctionSite` for both `main`
(`inFail = false`) and `failureRegion` (`inFail = true`). -/
theorem hoistStateRel_mainOrFailure_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (proj : HoistFuncProjection source target edit)
    {extLayout : Relocation} (inFail : Bool) (b : Usize) (row : Nat) {s t : State World}
    (hmodS : s.currentModule = proj.modAtom)
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hmeta : HoistFrameMeta edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      proj.entryBlkS.params.val proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hsite : HoistMainOrFailureSite runtime source target edit proj extLayout inFail b row s t) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit proj.baseBefore proj.baseAfter
        proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout) s t := by
  have hmodT : t.currentModule = proj.modAtom := hmeta.1.symm.trans hmodS
  have hplacedS : ∀ off (hoff : off < proj.arrS.size),
      (source.blocks s.currentModule)[proj.baseBefore + off]? = some (proj.arrS[off]'hoff) := by
    rw [hmodS]; exact proj.placedS
  have hplacedT : ∀ off (hoff : off < proj.arrT.size),
      (target.blocks t.currentModule)[proj.baseAfter + off]? = some (proj.arrT[off]'hoff) := by
    rw [hmodT]; exact proj.placedT
  cases hsite with
  | inserted insRow hpred hrowLen hbaseT hentryT hnoShift hreadT horigRead hfresh hst hinfo hnotIns =>
    have hpcTPlain : t.frame.point.pc = CoreToFullSsa.blockPc after proj.baseAfter b.val + row := by
      have hcond : ¬ (b.val = h.val ∧ edit.index.val < row) := fun ⟨h1, h2⟩ => hnoShift h1 h2
      simpa only [hcond, ↓reduceIte] using hpcT
    obtain ⟨_, hrel', _⟩ := hoistStateRel_inserted_step edit inFail hinfo hmeta hproc hpcS hpcTPlain
      hvals hfresh horigRead hst
    have hdstSlot : insRow.start.dstSlot =
        CoreToFullSsa.slot proj.entryBlkT.params.val insRow.emitted.fresh := by
      simp only [StartAt.dstSlot, hentryT]
    refine WholeFunctionSite.inserted insRow hreadT hst ?_ hnotIns
    rw [hdstSlot]
    exact hrel'
  | failed old insRow hseg hreadS hreadT hrej hprocH hmetaH hvalsH hbaseS hbaseT hfailCast =>
    exact hoistStateRel_failed_site edit hsole old insRow hseg hreadS hreadT hrej hprocH
      hmetaH hvalsH hbaseS hbaseT ⟨proj.failBlk, proj.failBlkAt⟩ hfailCast
  | retainedPrim hnoShiftFail hblkS hblkT hrowS hrowT hinsS hinsT hnotHdrPref huses hsubst
      hprojS hprojT hop hexempt hdsts hfailTarget =>
    exact hoistStateRel_retainedPrim_site edit hsole inFail hfailReach hnoShiftFail
      proj.funcS proj.funcT hplacedS hplacedT proj.entryS proj.entryT hblkS hblkT hrowS hrowT
      hinsS hinsT hnotHdrPref huses hsubst proj.valTypesMono proj.literalEq hprojS hprojT hop
      hmeta hproc hpcS hpcT hvals hexempt hdsts hfailTarget
  | retainedControl hblkS hblkT hrowS hrowT hinsS hinsT hnotHdrPref huses hsubst
      hprojS hprojT hexempt hdirect hcont =>
    exact hoistStateRel_retainedControl_site edit hsole inFail
      proj.funcS proj.funcT hplacedS hplacedT proj.entryS proj.entryT hblkS hblkT hrowS hrowT
      hinsS hinsT hnotHdrPref huses hsubst hprojS hprojT hpcS hpcT hvals hexempt hdirect hcont
  | retainedTerm hblkS hblkT hrowS hrowT htmT huses hsubst hprojS hprojT hexempt hparam0
      hdirect hjumpData honCallLocal honCallExt honCallFun honCallApply =>
    rw [hrowS] at hpcS
    rw [hrowT] at hpcT
    exact hoistStateRel_retainedTerm_site edit hsole inFail hfailReach
      proj.funcS proj.funcT hplacedS hplacedT proj.entryS proj.entryT hblkS hblkT htmT huses hsubst
      hprojS hprojT hmeta hproc hpcS hpcT hvals hexempt hparam0 proj.blkParamsEq hdirect
      hjumpData honCallLocal honCallExt honCallFun honCallApply
  | stuck hstuck =>
    exact WholeFunctionSite.external (by rw [hstuck]; trivial)

/-- Static/local syntactic data for `HoistStateRel.predHoisted` at plain predecessor `pred`:
consumes `origArg`, `origVal`, `nm`, `addr`, and `horigRead` directly from `HoistStateRel.predHoisted`
(closing Carbon #460 R3 P2-1 with zero inversion of `PairedReachable`). -/
inductive HoistPredHoistedSite (source target : Program)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (proj : HoistFuncProjection source target edit)
    (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId) : Prop where
  | mk {blkS blkT hdrBlkS hdrBlkT : ssa.SsaBlock}
      {args argsRewritten : Specret.Values} {tm' : ssa.SsaTerm}
      {us : Specret.Values} {ftS ftT : Term} :
      before.blocks.val[pred]? = some blkS →
      after.blocks.val[pred]? = some blkT →
      row = blkS.instrs.val.length →
      row + 1 = blkT.instrs.val.length →
      blkS.term = .Jump (UScalar.cast .U32 h) args →
      blkT.term = tm' →
      opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us →
      argsRewritten.val.length = args.val.length →
      (∀ j, j ≠ edit.position.val → argsRewritten.val[j]? = args.val[j]?) →
      edit.position.val < args.val.length →
      args.val[edit.position.val]? = some origArg →
      argsRewritten.val[edit.position.val]? = some nm →
      edit.rest.val[nm.val]?.getD nm = nm →
      opt.ir.term_subst_uses (.Jump (UScalar.cast .U32 h) argsRewritten) edit.rest = ok tm' →
      CoreToFullSsa.term before proj.baseBefore proj.entryBlkS.params.val proj.localBefore blkS.term proj.linkBefore = some ftS →
      CoreToFullSsa.term after proj.baseAfter proj.entryBlkT.params.val proj.localAfter tm' proj.linkAfter = some ftT →
      before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkS →
      after.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some hdrBlkT →
      hdrBlkT.params = hdrBlkS.params →
      hdrBlkS.params = edit.block.params →
      (∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u) →
      (hpidxHdr : edit.position.val < hdrBlkS.params.val.length) →
      hdrBlkS.params.val[edit.position.val]'hpidxHdr = edit.parameter →
      (∀ j (hj : j < hdrBlkS.params.val.length), edit.position.val < j →
        hdrBlkS.params.val[j]'hj ≠ edit.parameter) →
      (∀ j (hj : j < hdrBlkS.params.val.length), j ≠ edit.position.val →
        hdrBlkS.params.val[j]'hj ≠ edit.parameter →
        TablePreservesDstExcept edit.rest (HoistExemptPrefix before edit) (hdrBlkS.params.val[j]'hj)) →
      (∀ id, ¬ HoistExemptPrefix before edit id →
        edit.rest.val[id.val]?.getD id ≠ edit.parameter) →
      (UScalar.cast .U32 h : ssa.BlockId).val = h.val →
      HoistPredHoistedSite source target edit proj inFail pred row origArg nm

/-- Discharges `HoistStateRel.predHoisted` directly via `hoistStateRel_hoistedJump_site`,
passing `horigRead` in 1 line without inverting `PairedReachable`. -/
theorem hoistStateRel_predHoisted_site {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (proj : HoistFuncProjection source target edit)
    {extLayout : Relocation} {inFail : Bool} {pred row : Nat} {origArg nm : ssa.ValId}
    {pending : Option BitSlice} {origVal : FullVal} {addr : Nat} {s t : State World}
    (hmodS : s.currentModule = proj.modAtom)
    (hmeta : HoistFrameMeta edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s t)
    (hproc : HoistProcessRel pending s.process t.process)
    (hst : StartedUpToReds s.process origVal addr t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before proj.baseBefore pred + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after proj.baseAfter pred + (row + 1))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      proj.entryBlkS.params.val proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (horigRead : (CoreToFullSsa.operand proj.entryBlkS.params.val origArg).read s.frame.regs = some origVal)
    (hnm : (CoreToFullSsa.operand proj.entryBlkT.params.val nm).read t.frame.regs = some (.matchCtx addr))
    (hsite : HoistPredHoistedSite source target edit proj inFail pred row origArg nm) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit proj.baseBefore proj.baseAfter
        proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout) s t := by
  have hmodT : t.currentModule = proj.modAtom := hmeta.1.symm.trans hmodS
  have hplacedS : ∀ off (hoff : off < proj.arrS.size),
      (source.blocks s.currentModule)[proj.baseBefore + off]? = some (proj.arrS[off]'hoff) := by
    rw [hmodS]; exact proj.placedS
  have hplacedT : ∀ off (hoff : off < proj.arrT.size),
      (target.blocks t.currentModule)[proj.baseAfter + off]? = some (proj.arrT[off]'hoff) := by
    rw [hmodT]; exact proj.placedT
  rcases hsite with ⟨hblkSAt, hblkTAt, hrowS, hrowT, htermS, htermT, huses, hlenRew, hotherRew,
    hpidxLt, horigAt, hnmAt, hnmRest, hsubst, hprojS, hprojT, hhdrS, hhdrT, hparamsEq, hhdrParams,
    hexempt, hpidxHdr, hparamAt, hparamLast, hotherPres, hparamNotAliased, hhCast⟩
  exact hoistStateRel_hoistedJump_site edit hsole inFail
    proj.funcS proj.funcT hplacedS hplacedT proj.entryS proj.entryT
    hblkSAt hblkTAt htermS htermT huses hlenRew hotherRew
    hpidxLt horigAt hnmAt hnmRest horigRead hsubst hprojS hprojT
    hhdrS hhdrT hparamsEq hhdrParams hmeta hproc hst
    (hrowS ▸ hpcS) (hrowT ▸ hpcT) hvals hnm hexempt
    hpidxHdr hparamAt hparamLast hotherPres hparamNotAliased hhCast

/-- **Exact `HoistStateRel.main h (edit.index + 1)` Continuation Version of `hoistStateRel_removed_site`:**
Consumes the removed `BsStartMatch` at `(h, edit.index)` on `s` (advancing `PairedReachable` by 1
silent source step via `start_success`), and hands the exact `HoistStateRel.main h.val (edit.index.val + 1)`
invariants + `PairedReachable` directly to `hcont`. -/
theorem hoistStateRel_removed_main_site {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    {baseBefore baseAfter : Nat} {localBefore : ssa.FuncId → Option Nat}
    {linkBefore : CoreToFullSsa.Link} {extLayout : Relocation}
    {arrS : Array Block} {entryBlkS failBlk : ssa.SsaBlock} {afterEntry : List ssa.ValId}
    {origVal : FullVal} {addr : Nat} {s t : State World}
    (hreached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hplacedS : ∀ off (hoff : off < arrS.size), (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    (hfailBlk : before.blocks.val[edit.fail.val]? = some failBlk)
    (hfailNoParams : failBlk.params.val = [])
    (hmapRes : edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter)
    (hmeta : HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout s t)
    (hst : StartedUpToReds s.process origVal addr t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + edit.index.val)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val + edit.index.val)
    (hvals : ValuesExcept edit.rest (HoistExemptPrefix before edit) entryBlkS.params.val afterEntry
      s.frame.regs t.frame.regs)
    (hpS : (CoreToFullSsa.operand entryBlkS.params.val edit.parameter).read s.frame.regs = some origVal)
    (hpT : (CoreToFullSsa.operand afterEntry edit.parameter).read t.frame.regs = some (.matchCtx addr))
    (hcont : ∀ (s' : State World),
      PairedReachable (step runtime source) (step runtime target) s₀ t₀ s' t →
      HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout s' t →
      SameProcess s'.process t.process →
      s'.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + (edit.index.val + 1) →
      t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val +
        (if h.val = h.val ∧ edit.index.val < edit.index.val + 1 then edit.index.val + 1 - 1 else edit.index.val + 1) →
      ValuesExcept edit.rest (HoistExemptMain before edit) entryBlkS.params.val afterEntry
        s'.frame.regs t.frame.regs →
      MatchStep (step runtime source)
        (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout) s'
        (step runtime target t)) :
    WholeFunctionSite runtime source target edit hsole
      (HoistStateRel edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout) s t := by
  have hidxLt : edit.index.val < edit.block.instrs.val.length :=
    (List.getElem?_eq_some_iff.mp edit.start).1
  have hcodeS := codeAt_instr_of_function hfuncS hplacedS hentryS edit.atHeader hidxLt hpcS
  have hinsEq : edit.block.instrs.val[edit.index.val]'hidxLt =
      .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) :=
    Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans edit.start)
  rw [hinsEq] at hcodeS
  obtain ⟨⟨instr, hinsAt, dsts', args', fail', hins', hdstsLen', hargsLen'⟩, _⟩ :=
    header_start_shape edit.selected
  have hsame : instr = .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) := by
    rw [BeamcProofs.Ssa.deref_val] at hinsAt
    exact Option.some.inj (hinsAt.symm.trans edit.start)
  rw [hsame] at hins'
  cases hins'
  have hdstsEq : edit.dsts.val = [edit.result] := by
    cases hd : edit.dsts.val with
    | nil => simp [hd] at hdstsLen'
    | cons d ds =>
      cases ds with
      | nil =>
        have h0 := edit.dst
        simp [hd] at h0
        simp [h0]
      | cons _ _ => simp [hd] at hdstsLen'
  have hargsEq : edit.args.val = [edit.parameter] := by
    cases ha : edit.args.val with
    | nil => simp [ha] at hargsLen'
    | cons a argTail =>
      cases argTail with
      | nil =>
        have h0 := edit.arg
        simp [ha] at h0
        simp [h0]
      | cons _ _ => simp [ha] at hargsLen'
  have hproj := start_projection baseBefore entryBlkS.params.val linkBefore hfailBlk hfailNoParams
    hdstsEq hargsEq
  rw [hproj] at hcodeS
  obtain ⟨procS', hst', hprocSame⟩ := hst
  let row : StartAt source before s h.val edit.index.val edit.result edit.parameter edit.fail :=
    ⟨baseBefore, entryBlkS.params.val, hpcS, hcodeS⟩
  refine WholeFunctionSite.removed row hpS hst' ?_
  let s' := startState s row.dstSlot addr procS'
  have hstepS : step runtime source s = .next [] s' := start_success row.code hpS hst'
  have hreached' : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s' t :=
    hreached.extend (by simpa only [List.append_nil] using Steps.next hstepS (.refl s')) (.refl t) rfl
  have hvalsMain := hoistRel_removed_to_main edit hvals hpT hmapRes (proc := procS')
  have hpcS' : s'.frame.point.pc =
      CoreToFullSsa.blockPc before baseBefore h.val + (edit.index.val + 1) := by
    simp only [s', startState, State.withRegs, State.advance, State.atPc, hpcS, Nat.add_assoc]
  have hpcT' : t.frame.point.pc = CoreToFullSsa.blockPc after baseAfter h.val +
      (if h.val = h.val ∧ edit.index.val < edit.index.val + 1 then edit.index.val + 1 - 1 else edit.index.val + 1) := by
    simpa only [Nat.lt_succ_self, and_self, ↓reduceIte, Nat.add_sub_cancel] using hpcT
  exact hcont s' hreached' hmeta hprocSame hpcS' hpcT' hvalsMain

/-! ### 4. Complete 5-Constructor `WholeFunctionLink` Assembly & End-to-End Refinement -/

/-- Complete evidence bundle for assembling a `WholeFunctionLink` over `HoistStateRel`:
- `headerPrefix` (`0 ≤ k < edit.index` AND `k = edit.index`) is discharged **automatically**
  from `proj` + `onMain` (ZERO extra per-step `headerPrefix` obligation!);
- `main`, `predHoisted`, `failureRegion`, and `external` dispatch constructively through
  `hoistStateRel_mainOrFailure_site`, `hoistStateRel_predHoisted_site`, and
  `hoistStateRel_external_site`, each receiving `PairedReachable`. -/
structure HoistWholeFunctionEvidence (runtime : Runtime World) (source target : Program)
    (s₀ t₀ : State World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) where
  sourceCore : ssa.SsaProgram
  targetCore : ssa.SsaProgram
  sourceFunction : sourceCore.functions.val[fi.val]? = some before
  targetFunction : targetCore.functions.val[fi.val]? = some after
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) sourceCore external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) targetCore external = some target
  proj : HoistFuncProjection source target edit
  extLayout : Relocation
  entry : HoistStateRel edit proj.baseBefore proj.baseAfter
    proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s₀ t₀
  onMain : ∀ (b row : Nat) (s t : State World),
    PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    HoistRowInBounds before h edit.index b row →
    HoistFrameMeta edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s t →
    SameProcess s.process t.process →
    s.frame.point.pc = CoreToFullSsa.blockPc before proj.baseBefore b + row →
    t.frame.point.pc = CoreToFullSsa.blockPc after proj.baseAfter b +
      (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
    ValuesExcept edit.rest (HoistExemptMain before edit)
      proj.entryBlkS.params.val proj.entryBlkT.params.val s.frame.regs t.frame.regs →
    ∃ (bU : Usize), bU.val = b ∧
      HoistMainOrFailureSite runtime source target edit proj extLayout false bU row s t
  onPredHoisted : ∀ (inFail : Bool) (pred row : Nat) (origArg nm : ssa.ValId)
    (pending : Option BitSlice) (origVal : FullVal) (addr : Nat) (s t : State World),
    PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    HoistPredHoistedInfo edit inFail pred row origArg nm →
    HoistFrameMeta edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s t →
    HoistProcessRel pending s.process t.process →
    StartedUpToReds s.process origVal addr t.process →
    s.frame.point.pc = CoreToFullSsa.blockPc before proj.baseBefore pred + row →
    t.frame.point.pc = CoreToFullSsa.blockPc after proj.baseAfter pred + (row + 1) →
    ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      proj.entryBlkS.params.val proj.entryBlkT.params.val s.frame.regs t.frame.regs →
    (CoreToFullSsa.operand proj.entryBlkS.params.val origArg).read s.frame.regs = some origVal →
    (CoreToFullSsa.operand proj.entryBlkT.params.val nm).read t.frame.regs = some (.matchCtx addr) →
    HoistPredHoistedSite source target edit proj inFail pred row origArg nm
  onFailureRegion : ∀ (b : Usize) (row : Nat) (s t : State World),
    PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    (∃ blk, before.blocks.val[b.val]? = some blk ∧ row ≤ blk.instrs.val.length) →
    FailureReachable before h (UScalar.cast .Usize edit.fail) b →
    HoistFrameMeta edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s t →
    SameProcess s.process t.process →
    s.frame.point.pc = CoreToFullSsa.blockPc before proj.baseBefore b.val + row →
    t.frame.point.pc = CoreToFullSsa.blockPc after proj.baseAfter b.val + row →
    ValuesExcept edit.rest (HoistExemptFailure before edit)
      proj.entryBlkS.params.val proj.entryBlkT.params.val s.frame.regs t.frame.regs →
    (b.val ≠ h.val) ∧
      HoistMainOrFailureSite runtime source target edit proj extLayout true b row s t
  onExternal : ∀ (s t : State World),
    PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    FrameAgreement extLayout s.frame t.frame →
    List.Forall₂ (HoistContRel edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout) s.stack t.stack →
    SameProcess s.process t.process →
    HoistExternalSite runtime source target edit proj.baseBefore proj.baseAfter
      proj.entryBlkS.params.val proj.entryBlkT.params.val extLayout s t

/-- **Complete 5-Constructor `WholeFunctionLink` Assembly (`hoistStateRel_wholeFunctionLink`):**
Dispatches all 5 constructors of `HoistStateRel` (`main`, `predHoisted`, `headerPrefix`,
`failureRegion`, `external`) inside `WholeFunctionLink.classify`, discharging the entire
header prefix (`0 ≤ k < edit.index`) and removed `BsStartMatch` (`k = edit.index`) automatically
from `HoistFuncProjection` and composing `headerPrefix edit.index → main h (edit.index + 1)`. -/
def hoistStateRel_wholeFunctionLink {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (ev : HoistWholeFunctionEvidence runtime source target s₀ t₀ edit) :
    WholeFunctionLink runtime source target s₀ t₀ edit hsole where
  sourceCore := ev.sourceCore
  targetCore := ev.targetCore
  sourceFunction := ev.sourceFunction
  targetFunction := ev.targetFunction
  external := ev.external
  sourceProjection := ev.sourceProjection
  targetProjection := ev.targetProjection
  related := HoistStateRel edit ev.proj.baseBefore ev.proj.baseAfter
    ev.proj.entryBlkS.params.val ev.proj.entryBlkT.params.val ev.extLayout
  entry := ev.entry
  classify := fun s t hreached hrel => by
    have classifyMain : ∀ (b row : Nat) (s' t' : State World),
        PairedReachable (step runtime source) (step runtime target) s₀ t₀ s' t' →
        HoistRowInBounds before h edit.index b row →
        HoistFrameMeta edit ev.proj.baseBefore ev.proj.baseAfter
          ev.proj.entryBlkS.params.val ev.proj.entryBlkT.params.val ev.extLayout s' t' →
        SameProcess s'.process t'.process →
        s'.frame.point.pc = CoreToFullSsa.blockPc before ev.proj.baseBefore b + row →
        t'.frame.point.pc = CoreToFullSsa.blockPc after ev.proj.baseAfter b +
          (if b = h.val ∧ edit.index.val < row then row - 1 else row) →
        ValuesExcept edit.rest (HoistExemptMain before edit)
          ev.proj.entryBlkS.params.val ev.proj.entryBlkT.params.val s'.frame.regs t'.frame.regs →
        WholeFunctionSite runtime source target edit hsole
          (HoistStateRel edit ev.proj.baseBefore ev.proj.baseAfter
            ev.proj.entryBlkS.params.val ev.proj.entryBlkT.params.val ev.extLayout) s' t' := by
      intro b row s' t' hreach' hbounds hmeta hproc hpcS hpcT hvals
      obtain ⟨bU, hbU, hsite⟩ := ev.onMain b row s' t' hreach' hbounds hmeta hproc hpcS hpcT hvals
      subst hbU
      have hmodS : s'.currentModule = ev.proj.modAtom := hmeta.2.2.2.2.2.trans ev.proj.modAtomEq.symm
      exact hoistStateRel_mainOrFailure_site edit hsole ev.proj false bU row hmodS
        (by intro hcontra; cases hcontra) hmeta hproc hpcS hpcT hvals hsite
    cases hrel with
    | main b row hbounds hmeta hproc hpcS hpcT hvals =>
      exact classifyMain b row s t hreached hbounds hmeta hproc hpcS hpcT hvals
    | predHoisted inFail pred row origArg nm pending origVal addr hinfo hmeta hproc hst hpcS hpcT hvals horigRead hnm =>
      have hmodS : s.currentModule = ev.proj.modAtom := hmeta.2.2.2.2.2.trans ev.proj.modAtomEq.symm
      have hsite :=
        ev.onPredHoisted inFail pred row origArg nm pending origVal addr s t hreached
          hinfo hmeta hproc hst hpcS hpcT hvals horigRead hnm
      exact hoistStateRel_predHoisted_site edit hsole ev.proj hmodS hmeta hproc hst hpcS hpcT
        hvals horigRead hnm hsite
    | headerPrefix k hk pending origVal addr hmeta hproc hst hpcS hpcT hvals hpS hpT =>
      have hmodS : s.currentModule = ev.proj.modAtom := hmeta.2.2.2.2.2.trans ev.proj.modAtomEq.symm
      have hmodT : t.currentModule = ev.proj.modAtom := hmeta.1.symm.trans hmodS
      have hplacedS : ∀ off (hoff : off < ev.proj.arrS.size),
          (source.blocks s.currentModule)[ev.proj.baseBefore + off]? = some (ev.proj.arrS[off]'hoff) := by
        rw [hmodS]; exact ev.proj.placedS
      have hplacedT : ∀ off (hoff : off < ev.proj.arrT.size),
          (target.blocks t.currentModule)[ev.proj.baseAfter + off]? = some (ev.proj.arrT[off]'hoff) := by
        rw [hmodT]; exact ev.proj.placedT
      by_cases hkLt : k < edit.index.val
      · exact hoistStateRel_headerPrefix_site edit hsole hkLt
          ev.proj.funcS ev.proj.funcT hplacedS hplacedT ev.proj.entryS ev.proj.entryT
          (ev.proj.headerPrefixInstrEq k hkLt) hmeta hproc hst hpcS hpcT hvals hpS hpT
      · have hkEq : k = edit.index.val := Nat.le_antisymm hk (Nat.not_lt.mp hkLt)
        subst hkEq
        refine hoistStateRel_removed_main_site edit hsole hreached
          ev.proj.funcS hplacedS ev.proj.entryS ev.proj.failBlkAt ev.proj.failNoParams ev.proj.mapRes
          hmeta hst hpcS hpcT hvals hpS hpT ?_
        intro s' hreach' hmeta' hproc' hpcS' hpcT' hvals'
        have hboundsHdr : HoistRowInBounds before h edit.index h.val (edit.index.val + 1) :=
          ⟨⟨edit.block, edit.atHeader, Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp edit.start).1⟩,
            fun _ => Nat.lt_succ_self _⟩
        exact (classifyMain h.val (edit.index.val + 1) s' t hreach' hboundsHdr hmeta' hproc' hpcS' hpcT' hvals').toSite.matches
    | failureRegion b row hblkRow hreach hmeta hproc hpcS hpcT hvals =>
      have hmodS : s.currentModule = ev.proj.modAtom := hmeta.2.2.2.2.2.trans ev.proj.modAtomEq.symm
      obtain ⟨hneH, hsite⟩ :=
        ev.onFailureRegion b row s t hreached hblkRow hreach hmeta hproc hpcS hpcT hvals
      have hpcT' : t.frame.point.pc = CoreToFullSsa.blockPc after ev.proj.baseAfter b.val +
          (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) := by
        simpa only [hneH, false_and, ↓reduceIte] using hpcT
      exact hoistStateRel_mainOrFailure_site edit hsole ev.proj true b row hmodS
        (fun _ => hreach) hmeta hproc hpcS hpcT' hvals hsite
    | external hframe hstack hproc =>
      exact hoistStateRel_external_site edit hsole hframe hstack hproc
        (ev.onExternal s t hreached hframe hstack hproc)

/-- Direct `Linked` certificate (ready for `semantic_refinement_ext`) from `HoistWholeFunctionEvidence`. -/
def hoistStateRel_toLinked {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (ev : HoistWholeFunctionEvidence runtime source target s₀ t₀ edit) :
    Linked runtime source target s₀ t₀ edit :=
  (hoistStateRel_wholeFunctionLink hsole ev).toLinked

/-- **Single-Edit End-to-End Multi-Step Trace Refinement (`Refines runtime source target s₀ t₀`):**
Derives full observable trace refinement + final-run preservation for a single `Hoist` edit
from `HoistWholeFunctionEvidence` via `hoistStateRel_wholeFunctionLink` and `WholeFunctionLink.refines`. -/
theorem hoistStateRel_refines {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (ev : HoistWholeFunctionEvidence runtime source target s₀ t₀ edit) :
    Refines runtime source target s₀ t₀ :=
  (hoistStateRel_wholeFunctionLink hsole ev).refines

/-- **Full Pass Wiring into `semantic_refinement_ext` (`BsmExt.opt.bsm.hoist_starts`):**
Composes `hoistStateRel_wholeFunctionLink` across every accepted header rewrite in the real
extracted PR #410 `BsmExt.opt.bsm.hoist_starts` loop to derive end-to-end
`Refines runtime (program before) (program after) (entry before) (entry after)`. -/
theorem hoistStateRel_semantic_refinement_ext (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (evidence : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h),
      SoleUseAtStart f h edit.index edit.parameter →
      HasContextEdge f edit.position edit.marks edit.incoming →
      Nonempty (HoistWholeFunctionEvidence runtime (program f) (program g) (entry f) (entry g) edit)) :
    Refines runtime (program before) (program after) (entry before) (entry after) :=
  semantic_refinement_ext_wholeFunction runtime run program entry fun edit hsole hctx =>
    let ⟨ev⟩ := evidence edit hsole hctx
    ⟨hoistStateRel_wholeFunctionLink hsole ev⟩

end BeamcProofs.Opt.Extracted.Bsm
