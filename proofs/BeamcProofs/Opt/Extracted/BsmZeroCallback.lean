import BeamcProofs.Opt.Extracted.BsmProgramEvidence

/-!
# Front A-12: Zero-Callback End-to-End Refinement for `BsmExt.opt.bsm.hoist_starts`

This module eliminates ALL remaining per-step in-function callbacks (`onMain`, `onPredHoisted`,
`onFailureRegion`) on top of `BsmProgramEvidence` (which already eliminated `onExternal`, `entry`,
and `onHeaderModule`), keeping **0 Rust edits / 0 `BeamcCore/**` edits / 0 `*Cbv` transitive
dependencies**:

1. **Constructive Dichotomies & Invariants**:
   - `started_or_rejectsStart`: every `(proc, v)` either satisfies `∃ addr proc', Started proc v addr proc'`
     or `RejectsStart proc v`;
   - `failureReachable_ne_header`: `FailureReachable before h (UScalar.cast .Usize edit.fail) b → b.val ≠ h.val`
     directly from `edit.distinct`.
2. **Unified In-Function Call & RedsCheck Discharge (`hoistInFunc_*`)**:
   - `hoistInFunc_invokeExport_match`, `hoistInFunc_callLocal_match`, `hoistInFunc_callExt_match`,
     `hoistInFunc_callFun_match`, `hoistInFunc_apply_match`, `hoistInFunc_redsCheck_match`, and
     `hoistInFunc_controlContinuations`: constructively discharge EVERY `.control` instruction
     continuation (`ControlInstrContinuations`) and EVERY tail-call terminator continuation in
     `HoistMainOrFailureSite.retainedTerm` from `HoistExtProgramLayout` + `hoistContRel_push_return`.
3. **Constructive Failure-Path `Segment` Builder (`hoistZero_build_failed_segment`)**:
   - Constructively executes a plain predecessor's `Jump h args` plus the entire header prefix
     `0 .. edit.index - 1` (`HeaderPrefix`: `.RedsCheck` / `.Line` via `header_start_shape edit.selected`)
     to produce `Segment runtime source s costs atHeader`, `StartAt source before atHeader ...`,
     `HoistFrameMeta`, `SameProcess`, and `ValuesExcept ... (HoistExemptFailure before edit)`
     (automatic because every header parameter is in `HoistExemptFailure`)!
4. **Pure Static Layout (`HoistFuncStaticLayout`) & Zero-Callback Assembly**:
   - `hoistZero_callbacks`, `hoistZero_wholeFunctionLink`, `hoistZero_toLinked`, `hoistZero_refines`,
     and `hoistZero_semantic_refinement_ext`: 100% zero per-step callbacks across all 5 phases of
     `HoistStateRel`.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

variable {World : Type}

/-! ### 1. Constructive Dichotomies & Static Helpers -/

private theorem charge_events_nil_zero (slice budget cost : Nat) :
    eraseInternalEvents (charge slice budget cost).1 = [] := by
  unfold charge
  split <;> simp [yieldTrace, eraseInternalEvents]

private theorem writeMany_eq_foldl_zero (regs : RegFile) (dsts : List Nat) (vals : List FullVal) :
    regs.writeMany dsts vals =
      if dsts.length = vals.length then
        some ((dsts.zip vals).foldl (fun r (d, v) => r.write d v) regs)
      else none := by
  induction dsts generalizing regs vals with
  | nil => cases vals <;> rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [RegFile.writeMany, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons]
      exact ih (regs.write d v) vs

/-- Constructive dichotomy for `BsStartMatch`: every value `v` in any process `proc` either
succeeds (`Started proc v addr proc'`) or is rejected (`RejectsStart proc v`). -/
theorem started_or_rejectsStart (proc : Process World) (v : FullVal) :
    (∃ addr proc', Started proc v addr proc') ∨ RejectsStart proc v := by
  cases v with
  | bitstring slice =>
    exact Or.inl ⟨proc.heap.size, { proc with heap := proc.heap.push ⟨slice, 0⟩ },
      Or.inl ⟨slice, rfl, rfl, rfl⟩⟩
  | matchCtx addr =>
    cases h : proc.heap[addr]? with
    | none => exact Or.inr h
    | some ctx =>
      exact Or.inl ⟨addr, proc, Or.inr ⟨rfl, by simp [h], rfl⟩⟩
  | _ => exact Or.inr trivial

/-- Every block reachable in the failure region `FailureReachable before h (UScalar.cast .Usize edit.fail)`
is distinct from the header block `h` (directly from `edit.distinct`). -/
theorem failureReachable_ne_header {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) {b : Usize}
    (hreach : FailureReachable before h (UScalar.cast .Usize edit.fail) b) :
    b.val ≠ h.val := by
  cases hreach with
  | start => exact fun hEq => edit.distinct (UScalar.eq_of_val_eq hEq)
  | next _ _ _ hne => exact fun hEq => hne (UScalar.eq_of_val_eq hEq)

/-! ### 2. Unified In-Function Call & RedsCheck Discharge (`hoistInFunc_*`) -/

private theorem zc_prepend_assoc (a b : Trace) (st : TracedStep (State World)) :
    (st.prepend b).prepend a = st.prepend (a ++ b) := by
  cases st <;> simp [TracedStep.prepend, List.append_assoc]

private theorem hoistInFunc_raise_gen (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {pre pre' : Trace} {exc : Exception}
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : step runtime source s =
      ({ s with process := procS }.raise exc).prepend pre) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (({ t with process := procT }.raise exc).prepend pre') := by
  have ⟨hshS, hshT⟩ := hoistContRel_handlers_empty hmeta.2.1
  have hsrc : step runtime source s =
      .done (pre ++ ([.evExit exc])) (.exited exc) := by
    rw [hleft]
    simp only [State.raise, unwind_empty_handlers procS exc s.frame s.stack hmeta.2.2.1 hshS,
      TracedStep.prepend]
  have htgt : (({ t with process := procT }.raise exc).prepend pre') =
      .done (pre' ++ ([.evExit exc])) (.exited exc) := by
    simp only [State.raise, unwind_empty_handlers procT exc t.frame t.stack hmeta.2.2.2.1 hshT,
      TracedStep.prepend]
  rw [htgt]
  refine ⟨[], _, s, .refl s, hsrc, ?_⟩
  simp only [List.nil_append, eraseInternalEvents_append, hpre]

private theorem hoistInFunc_raise_prepend_match (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {events : Trace} {exc : Exception}
    (hmeta : HoistFrameMeta edit baseBefore baseAfter beforeEntry afterEntry extLayout s t)
    (hleft : step runtime source s =
      (({ s with process := procS }.raise exc).prepend events).prepend (s.charge runtime 1).1) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      ((({ t with process := procT }.raise exc).prepend events).prepend (t.charge runtime 1).1) := by
  have hpre : eraseInternalEvents ((s.charge runtime 1).1 ++ events) =
      eraseInternalEvents ((t.charge runtime 1).1 ++ events) := by
    simp only [eraseInternalEvents_append, State.charge, charge_events_nil_zero]
  rw [zc_prepend_assoc] at hleft
  rw [zc_prepend_assoc]
  exact hoistInFunc_raise_gen runtime edit hmeta hpre hleft

private theorem hoistInFunc_return_gen (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {pre pre' : Trace} {val : FullVal}
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess procS procT)
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : step runtime source s =
      (returnValue { s with process := procS } val).prepend pre) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      ((returnValue { t with process := procT } val).prepend pre') := by
  unfold returnValue at hleft ⊢
  cases hnilS : s.stack with
  | nil =>
    rw [hnilS] at hstack
    cases hnilT : t.stack with
    | nil =>
      unfold returnValues at hleft ⊢
      simp only [hnilS, TracedStep.prepend] at hleft
      simp only [TracedStep.prepend]
      refine ⟨[], _, s, .refl s, hleft, ?_⟩
      simp only [List.nil_append, eraseInternalEvents_append, hpre]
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
          rw [hdstT, writeMany_eq_foldl_zero]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = [val].length
          · simp only [hlen, ↓reduceIte, TracedStep.prepend]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = [val].length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip [val]).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            let sn : State World := ⟨{ cS.frame with regs := rS' }, restS, procS⟩
            have hnextS : step runtime source s =
                .next (pre ++ ([])) sn := by
              rw [hleft]; unfold returnValues; simp only [hnilS, hdstS, writeMany_eq_foldl_zero,
                hlenS, ↓reduceIte, TracedStep.prepend, sn, rS']
            refine StrictMatchStep.of_one_step hnextS ?_ ?_
            · simp only [eraseInternalEvents_append, hpre]
            · exact HoistStateRel.main b row hbounds ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc hpcS hpcT
                (hvals.foldl_write dsts [val] hpres)
          · simp only [hlen, ↓reduceIte, TracedStep.prepend, StrictMatchStep]
        | inFailure b row dsts hblkRow hreach hmod hmodSrc hhS hhT hcaught hpcS hpcT hvals hdstS hdstT hpres =>
          rw [hdstT, writeMany_eq_foldl_zero]
          by_cases hlen : (dsts.map (CoreToFullSsa.slot afterEntry)).length = [val].length
          · simp only [hlen, ↓reduceIte, TracedStep.prepend]
            have hlenS : (dsts.map (CoreToFullSsa.slot beforeEntry)).length = [val].length := by
              simpa [List.length_map] using hlen
            let rS' := ((dsts.map (CoreToFullSsa.slot beforeEntry)).zip [val]).foldl
              (fun r (d, v) => r.write d v) cS.frame.regs
            let sn : State World := ⟨{ cS.frame with regs := rS' }, restS, procS⟩
            have hnextS : step runtime source s =
                .next (pre ++ ([])) sn := by
              rw [hleft]; unfold returnValues; simp only [hnilS, hdstS, writeMany_eq_foldl_zero,
                hlenS, ↓reduceIte, TracedStep.prepend, sn, rS']
            refine StrictMatchStep.of_one_step hnextS ?_ ?_
            · simp only [eraseInternalEvents_append, hpre]
            · exact HoistStateRel.failureRegion b row hblkRow hreach ⟨hmod, htail, hhS, hhT, hcaught, hmodSrc⟩ hproc
                hpcS hpcT (hvals.foldl_write dsts [val] hpres)
          · simp only [hlen, ↓reduceIte, TracedStep.prepend, StrictMatchStep]
        | inExternal hca =>
          cases hwrT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) [val] with
          | none => simp [TracedStep.prepend, StrictMatchStep]
          | some rT' =>
            obtain ⟨rS', hwrS, hregs'⟩ :=
              hca.frame.regs.writeMany (extLayout.injective _ _) hca.destinations hwrT
            let sn : State World := ⟨{ cS.frame with regs := rS' }, restS, procS⟩
            have hnextS : step runtime source s =
                .next (pre ++ ([])) sn := by
              rw [hleft]; unfold returnValues; simp only [hnilS, hwrS, TracedStep.prepend, sn]
            simp only [TracedStep.prepend]
            refine StrictMatchStep.of_one_step hnextS ?_ ?_
            · simp only [eraseInternalEvents_append, hpre]
            · exact HoistStateRel.external
                ⟨hca.frame.location, hregs', hca.frame.sourceHandlers, hca.frame.targetHandlers,
                  hca.frame.sourceCaught, hca.frame.targetCaught⟩
                htail hproc

private theorem hoistInFunc_return_prepend_match (runtime : Runtime World)
    {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {beforeEntry afterEntry : List ssa.ValId}
    {extLayout : Relocation} {s t : State World}
    {procS procT : Process World} {events : Trace} {val : FullVal}
    (hstack : List.Forall₂ (HoistContRel edit baseBefore baseAfter beforeEntry afterEntry extLayout)
      s.stack t.stack)
    (hproc : SameProcess procS procT)
    (hleft : step runtime source s =
      ((returnValue { s with process := procS } val).prepend events).prepend (s.charge runtime 1).1) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit baseBefore baseAfter beforeEntry afterEntry extLayout) s
      (((returnValue { t with process := procT } val).prepend events).prepend (t.charge runtime 1).1) := by
  have hpre : eraseInternalEvents ((s.charge runtime 1).1 ++ events) =
      eraseInternalEvents ((t.charge runtime 1).1 ++ events) := by
    simp only [eraseInternalEvents_append, State.charge, charge_events_nil_zero]
  rw [zc_prepend_assoc] at hleft
  rw [zc_prepend_assoc]
  exact hoistInFunc_return_gen runtime edit hstack hproc hpre hleft

/-- `hoistInFunc_invokeExport_match` for `invokeResolved` from re-charged states, behind prefixes with
the same observable events (`APPLY-VIA-CALLFUN`, Bsm ruling B). -/
theorem hoistInFunc_invokeResolved_gen (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {s t : State World}
    {m n : Nat} {args : List FullVal} {sm tm : CallMode}
    {dsts : List ssa.ValId} {rs rt : Nat} {pre pre' : Trace}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : sm ≠ .tail → ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hmode : match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ∃ d, dsts = [d] ∧
          sd = CoreToFullSsa.slot lay.proj.entryBlkS.params.val d ∧
          td = CoreToFullSsa.slot lay.proj.entryBlkT.params.val d ∧
          TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | .keepMany sds, .keepMany tds =>
        sds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) ∧
        tds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) ∧
        ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | _, _ => False)
    (hpre : eraseInternalEvents pre = eraseInternalEvents pre')
    (hleft : step runtime source s =
      (invokeResolved runtime source.exports { s with process := { s.process with reds := rs } }
        m n args sm).prepend pre) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout) s
      ((invokeResolved runtime target.exports { t with process := { t.process with reds := rt } }
        m n args tm).prepend pre') := by
  have hsaved : List.Forall₂
      (HoistContRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      (callStack s sm) (callStack t tm) := by
    cases sm with
    | tail =>
      cases tm with
      | tail => exact hmeta.2.1
      | keep _ => exact False.elim hmode
      | keepMany _ => exact False.elim hmode
    | keep sd =>
      cases tm with
      | tail => exact False.elim hmode
      | keep td =>
        obtain ⟨d, _, hsd, htd, hpres⟩ := hmode
        exact hoistContRel_push_return edit inFail hfailReach hnoShiftFail
          (hblkRow (by intro hc; cases hc)) hnotHeaderPrefix
          hmeta hpcS hpcT hvals (dsts := [d]) (by simp [hsd]) (by simp [htd])
          (fun x hx => by cases List.mem_singleton.mp hx; exact hpres)
      | keepMany _ => exact False.elim hmode
    | keepMany sds =>
      cases tm with
      | tail => exact False.elim hmode
      | keep _ => exact False.elim hmode
      | keepMany tds =>
        obtain ⟨hsds, htds, hpres⟩ := hmode
        exact hoistContRel_push_return edit inFail hfailReach hnoShiftFail
          (hblkRow (by intro hc; cases hc)) hnotHeaderPrefix
          hmeta hpcS hpcT hvals (dsts := dsts) (by simp [hsds]) (by simp [htds]) hpres
  have hproc0 : SameProcess { s.process with reds := rs } { t.process with reds := rt } := by
    unfold SameProcess at hproc ⊢; simpa using hproc
  obtain ⟨hbif, hundef, hfnS, _⟩ := lay.exportsRel m n args.length
  cases hsrcExp : source.exports m n args.length with
  | function pcS =>
    obtain ⟨pcT, htgtExp, hrel⟩ := hfnS pcS hsrcExp
    simp only [invokeResolved, hsrcExp] at hleft
    simp only [invokeResolved, htgtExp]
    exact hoistStateRel_entry_gen runtime edit (s0 := { s with process := { s.process with reds := rs } })
      (t0 := { t with process := { t.process with reds := rt } }) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hproc0
      (hoistProgram_calleeEntry lay hrel) hsaved hpre hleft
  | builtin =>
    have htgtExp : target.exports m n args.length = .builtin := hbif.mp hsrcExp
    have hsp : ({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } := hproc
    have hcalls := Runtime.bifCall_reds (runtime := runtime) (process := s.process)
      (other := t.process) hsp
    have hmodEq : s.frame.point.modAtom = t.frame.point.modAtom := hmeta.1
    let res := runtime.bifCall t.process t.frame.point.modAtom m n args
    let procS' : Process World := { s.process with reds := rs, world := res.2.1 }
    let procT' : Process World := { t.process with reds := rt, world := res.2.1 }
    have hprocOut : SameProcess procS' procT' := by
      have hhe : s.process.heap = t.process.heap := by simpa using congrArg Process.heap hsp
      have hpid : s.process.pid = t.process.pid := by simpa using congrArg Process.pid hsp
      have hmb : s.process.mailbox = t.process.mailbox := by simpa using congrArg Process.mailbox hsp
      change ({ procS' with reds := 0 } : Process World) = { procT' with reds := 0 }
      cases hsP : s.process with
      | mk pS rS hS mbS wS =>
        cases htP : t.process with
        | mk pT rT hT mbT wT =>
          simp only [hsP, htP] at hhe hpid hmb
          simp [procS', procT', hsP, htP, hhe, hpid, hmb]
    have hprependAssoc : ∀ (a b : Trace) (step' : TracedStep (State World)),
        (step'.prepend b).prepend a = step'.prepend (a ++ b) := by
      intro a b step'; cases step' <;> simp [TracedStep.prepend, List.append_assoc]
    have hleftBif : step runtime source s =
        ((match res.1 with
          | .returned val =>
            match sm with
            | .tail => returnValue { s with process := procS' } val
            | .keep sd => .next [] (({ s with process := procS' }).advance.withRegs (s.frame.regs.write sd val))
            | .keepMany [sd] => .next [] (({ s with process := procS' }).advance.withRegs (s.frame.regs.write sd val))
            | .keepMany _ => .stuck
          | .raised exc => { s with process := procS' }.raise exc).prepend (pre ++ res.2.2)) := by
      rw [hleft]
      dsimp only [res, procS']
      simp only [invokeResolved, hsrcExp, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule,
        hcalls, hmodEq, hprependAssoc]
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
        ((match res.1 with
          | .returned val =>
            match tm with
            | .tail => returnValue { t with process := procT' } val
            | .keep td => .next [] (({ t with process := procT' }).advance.withRegs (t.frame.regs.write td val))
            | .keepMany [td] => .next [] (({ t with process := procT' }).advance.withRegs (t.frame.regs.write td val))
            | .keepMany _ => .stuck
          | .raised exc => { t with process := procT' }.raise exc).prepend (pre' ++ res.2.2)) := by
      dsimp only [res, procT']
      simp only [invokeResolved, htgtExp, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule,
        hprependAssoc]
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
    have hmkRel : ∀ (hnt : sm ≠ .tail) (val : FullVal) (d : ssa.ValId)
        (hpres : TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d),
        HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
          (({ s with process := procS' }).advance.withRegs
            (s.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkS.params.val d) val))
          (({ t with process := procT' }).advance.withRegs
            (t.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkT.params.val d) val)) := by
      intro hnt val d hpres
      obtain ⟨blk, hblkAt, hrowLt⟩ := hblkRow hnt
      have hpcS' : (({ s with process := procS' }).advance.withRegs
            (s.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkS.params.val d) val)).frame.point.pc =
          CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + (row + 1) := by
        simp only [State.withRegs, State.advance, State.atPc, hpcS, Nat.add_assoc]
      have hmeta' : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
          (({ s with process := procS' }).advance.withRegs
            (s.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkS.params.val d) val))
          (({ t with process := procT' }).advance.withRegs
            (t.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkT.params.val d) val)) := hmeta
      have hvals' := hvals.write hpres val
      cases inFail with
      | false =>
        have hpcT' : (({ t with process := procT' }).advance.withRegs
              (t.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkT.params.val d) val)).frame.point.pc =
            CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
              (if b.val = h.val ∧ edit.index.val < row + 1 then row + 1 - 1 else row + 1) := by
          simp only [State.withRegs, State.advance, State.atPc, hpcT]
          by_cases hbh : b.val = h.val
          · have hgt := hnotHeaderPrefix hbh
            have hgt1 : edit.index.val < row + 1 := Nat.lt_succ_of_lt hgt
            simp only [hbh, hgt, hgt1, and_self, ↓reduceIte]
            omega
          · simp only [hbh, false_and, ↓reduceIte, Nat.add_assoc]
        have hboundsNext : HoistRowInBounds before h edit.index b.val (row + 1) :=
          ⟨⟨blk, hblkAt, Nat.succ_le_of_lt hrowLt⟩, fun hbh => Nat.lt_succ_of_lt (hnotHeaderPrefix hbh)⟩
        exact HoistStateRel.main b.val (row + 1) hboundsNext hmeta' hprocOut hpcS' hpcT' hvals'
      | true =>
        have hne : b.val ≠ h.val := hnoShiftFail rfl
        have hpcT' : (({ t with process := procT' }).advance.withRegs
              (t.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkT.params.val d) val)).frame.point.pc =
            CoreToFullSsa.blockPc after lay.proj.baseAfter b.val + (row + 1) := by
          simp only [State.withRegs, State.advance, State.atPc, hpcT, hne, false_and, ↓reduceIte, Nat.add_assoc]
        exact HoistStateRel.failureRegion b (row + 1) ⟨blk, hblkAt, Nat.succ_le_of_lt hrowLt⟩
          (hfailReach rfl) hmeta' hprocOut hpcS' hpcT' hvals'
    cases hinv : res.1 with
    | raised exc =>
      rw [hinv] at hleftBif
      exact hoistInFunc_raise_gen runtime edit hmeta hpreBif hleftBif
    | returned val =>
      rw [hinv] at hleftBif
      cases sm with
      | tail =>
        cases tm with
        | tail => exact hoistInFunc_return_gen runtime edit hmeta.2.1 hprocOut hpreBif hleftBif
        | keep _ => exact False.elim hmode
        | keepMany _ => exact False.elim hmode
      | keep sd =>
        cases tm with
        | tail => exact False.elim hmode
        | keep td =>
          obtain ⟨d, _, hsd, htd, hpres⟩ := hmode
          subst hsd; subst htd
          let sn := ({ s with process := procS' }).advance.withRegs
            (s.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkS.params.val d) val)
          simp only [TracedStep.prepend] at hleftBif ⊢
          refine StrictMatchStep.of_one_step hleftBif ?_ ?_
          · simp only [eraseInternalEvents_append, hpreBif, List.append_nil]
          · exact hmkRel (by intro hc; cases hc) val d hpres
        | keepMany _ => exact False.elim hmode
      | keepMany sds =>
        cases tm with
        | tail => exact False.elim hmode
        | keep _ => exact False.elim hmode
        | keepMany tds =>
          obtain ⟨hsds, htds, hpres⟩ := hmode
          cases dsts with
          | nil =>
            rw [htds]; simp [TracedStep.prepend, StrictMatchStep]
          | cons d drest =>
            cases drest with
            | cons _ _ =>
              rw [htds]; simp [TracedStep.prepend, StrictMatchStep]
            | nil =>
              rw [hsds] at hleftBif; rw [htds]
              let sn := ({ s with process := procS' }).advance.withRegs
                (s.frame.regs.write (CoreToFullSsa.slot lay.proj.entryBlkS.params.val d) val)
              simp only [List.map_cons, List.map_nil, TracedStep.prepend] at hleftBif ⊢
              refine StrictMatchStep.of_one_step hleftBif ?_ ?_
              · simp only [eraseInternalEvents_append, hpreBif, List.append_nil]
              · exact hmkRel (by intro hc; cases hc) val d (hpres d (List.mem_cons_self ..))
  | undefined =>
    have htgtExp : target.exports m n args.length = .undefined := hundef.mp hsrcExp
    simp only [invokeResolved, hsrcExp] at hleft
    simp only [invokeResolved, htgtExp]
    exact hoistInFunc_raise_gen runtime edit hmeta hpre hleft

/-- Unified `invokeExport` discharge for in-function calls (`main` or `failureRegion`) across
ALL 3 export outcomes (`.exported`, `.builtin`, `.undefined`) and ALL 3 `CallMode`s (`.tail`,
`.keep`, `.keepMany`). -/
theorem hoistInFunc_invokeExport_match (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {s t : State World}
    {m n : Nat} {args : List FullVal} {sm tm : CallMode}
    {dsts : List ssa.ValId} {events : Trace}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : sm ≠ .tail → ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hmode : match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ∃ d, dsts = [d] ∧
          sd = CoreToFullSsa.slot lay.proj.entryBlkS.params.val d ∧
          td = CoreToFullSsa.slot lay.proj.entryBlkT.params.val d ∧
          TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | .keepMany sds, .keepMany tds =>
        sds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) ∧
        tds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) ∧
        ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | _, _ => False)
    (hleft : step runtime source s =
      ((invokeExport runtime source.exports source.funs (s.charge runtime 1).2 m n args sm).prepend events).prepend
        (s.charge runtime 1).1) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout) s
      (((invokeExport runtime target.exports target.funs (t.charge runtime 1).2 m n args tm).prepend events).prepend
        (t.charge runtime 1).1) := by
  have hsaved : List.Forall₂
      (HoistContRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      (callStack s sm) (callStack t tm) := by
    cases sm with
    | tail =>
      cases tm with
      | tail => exact hmeta.2.1
      | keep _ => exact False.elim hmode
      | keepMany _ => exact False.elim hmode
    | keep sd =>
      cases tm with
      | tail => exact False.elim hmode
      | keep td =>
        obtain ⟨d, _, hsd, htd, hpres⟩ := hmode
        exact hoistContRel_push_return edit inFail hfailReach hnoShiftFail
          (hblkRow (by intro hc; cases hc)) hnotHeaderPrefix
          hmeta hpcS hpcT hvals (dsts := [d]) (by simp [hsd]) (by simp [htd])
          (fun x hx => by cases List.mem_singleton.mp hx; exact hpres)
      | keepMany _ => exact False.elim hmode
    | keepMany sds =>
      cases tm with
      | tail => exact False.elim hmode
      | keep _ => exact False.elim hmode
      | keepMany tds =>
        obtain ⟨hsds, htds, hpres⟩ := hmode
        exact hoistContRel_push_return edit inFail hfailReach hnoShiftFail
          (hblkRow (by intro hc; cases hc)) hnotHeaderPrefix
          hmeta hpcS hpcT hvals (dsts := dsts) (by simp [hsds]) (by simp [htds]) hpres
  have hcharge : ∀ (u : State World) (cost : Nat),
      (u.charge runtime cost).2 = { u with process := { u.process with reds := (u.charge runtime cost).2.process.reds } } := by
    intro u cost; simp [State.charge]
  have hcharge2 : ∀ (u : State World) (c1 c2 : Nat),
      ((u.charge runtime c1).2.charge runtime c2).2 =
        { u with process := { u.process with reds := ((u.charge runtime c1).2.charge runtime c2).2.process.reds } } := by
    intro u c1 c2; simp [State.charge]
  have hsilent : ∀ (u : State World) (cost : Nat), eraseInternalEvents (u.charge runtime cost).1 = [] := by
    intro u cost; simp only [State.charge, charge_events_nil_zero]
  have hsame : { s.process with reds := 0 } = { t.process with reds := 0 } := hproc
  cases hApply : runtime.isApply m n args.length
  · rw [invokeExport_of_not_apply _ _ _ _ _ hApply, zc_prepend_assoc, hcharge s 1] at hleft
    rw [invokeExport_of_not_apply _ _ _ _ _ hApply, zc_prepend_assoc, hcharge t 1]
    exact hoistInFunc_invokeResolved_gen runtime lay hfailReach hnoShiftFail hblkRow hnotHeaderPrefix
      hmeta hproc hpcS hpcT hvals hmode (by simp only [eraseInternalEvents_append, hsilent]) hleft
  · rw [invokeExport_of_apply _ _ _ _ _ hApply] at hleft
    rw [invokeExport_of_apply _ _ _ _ _ hApply]
    cases hu : unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      simp only [hu] at hleft ⊢
      simp only [zc_prepend_assoc] at hleft ⊢
      rw [hcharge2 s 1 cost] at hleft
      rw [hcharge2 t 1 cost]
      exact hoistInFunc_invokeResolved_gen runtime lay hfailReach hnoShiftFail hblkRow hnotHeaderPrefix
        hmeta hproc hpcS hpcT hvals hmode (by simp only [eraseInternalEvents_append, hsilent]) hleft
    | raise exc evs cost =>
      simp only [hu] at hleft ⊢
      simp only [zc_prepend_assoc] at hleft ⊢
      rw [hcharge2 s 1 cost] at hleft
      rw [hcharge2 t 1 cost]
      exact hoistInFunc_raise_gen runtime edit hmeta
        (by simp only [eraseInternalEvents_append, hsilent]) hleft
    | localFun funVal m' index arity captures xs evs cost =>
      simp only [hu] at hleft ⊢
      simp only [zc_prepend_assoc] at hleft ⊢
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
        exact hoistInFunc_raise_gen runtime edit hmeta hpre hleft
      · rw [if_neg harity] at hleft
        rw [if_neg harity]
        have harity' : xs.length = arity := by simpa using harity
        cases htgtFun : target.funs m' index with
        | none =>
          have hsrcNone : source.funs m' index = none := by
            cases found : source.funs m' index with
            | none => rfl
            | some se =>
              obtain ⟨te, hte, _⟩ := lay.funsRelSrc m' index se found
              rw [htgtFun] at hte
              cases hte
          simp only [hsrcNone] at hleft
          exact hoistInFunc_raise_gen runtime edit hmeta hpre hleft
        | some te =>
          by_cases hts : te.signature = ⟨arity, captures.length⟩
          · obtain ⟨se, hsrcFun, hss, hcallRel⟩ := lay.funsRel m' index te htgtFun
            have hlenApp : (xs ++ captures).length = te.signature.arity + te.signature.captures := by
              rw [List.length_append, harity', hts]
            simp only [hsrcFun, hss.trans hts, htgtFun, hts, ↓reduceIte] at hleft ⊢
            have hproc0 : SameProcess
                { s.process with reds := ((s.charge runtime 1).2.charge runtime cost).2.process.reds }
                { t.process with reds := ((t.charge runtime 1).2.charge runtime cost).2.process.reds } := by
              unfold SameProcess; simpa using hsame
            exact hoistStateRel_entry_gen runtime edit
              (s0 := { s with process := { s.process with reds := ((s.charge runtime 1).2.charge runtime cost).2.process.reds } })
              (t0 := { t with process := { t.process with reds := ((t.charge runtime 1).2.charge runtime cost).2.process.reds } })
              ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hproc0 (hoistProgram_calleeEntry lay (hlenApp ▸ hcallRel)) hsaved hpre hleft
          · obtain ⟨se, hsrcFun, hsig, _⟩ := lay.funsRel m' index te htgtFun
            have hss : ¬ se.signature = ⟨arity, captures.length⟩ := fun h => hts (hsig.symm.trans h)
            simp only [hsrcFun, hss, ↓reduceIte] at hleft
            simp only [htgtFun, hts, ↓reduceIte]
            exact hoistInFunc_raise_gen runtime edit hmeta hpre hleft

/-- Constructive `callLocal` discharge for in-function calls (`.tail` and `.keepMany`). -/
theorem hoistInFunc_callLocal_match (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {s t : State World}
    {pcS pcT : Nat} {vals : List FullVal} {sm tm : CallMode} {dsts : List ssa.ValId}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : sm ≠ .tail → ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (htgt : HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
      lay.proj.modAtom pcS pcT vals.length)
    (hmode : match sm, tm with
      | .tail, .tail => True
      | .keepMany sds, .keepMany tds =>
        sds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) ∧
        tds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) ∧
        ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | _, _ => False)
    (hleft : step runtime source s = callLocal runtime s pcS vals sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      s (callLocal runtime t pcT vals tm) := by
  have hmodS : s.currentModule = lay.proj.modAtom := hmeta.2.2.2.2.2.trans lay.proj.modAtomEq.symm
  have hmodT : t.currentModule = lay.proj.modAtom := hmeta.1.symm.trans hmodS
  have hsaved : List.Forall₂
      (HoistContRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      (callStack s sm) (callStack t tm) := by
    cases sm with
    | tail =>
      cases tm with
      | tail => exact hmeta.2.1
      | keep _ => exact False.elim hmode
      | keepMany _ => exact False.elim hmode
    | keep _ => exact False.elim hmode
    | keepMany sds =>
      cases tm with
      | tail => exact False.elim hmode
      | keep _ => exact False.elim hmode
      | keepMany tds =>
        obtain ⟨hsds, htds, hpres⟩ := hmode
        exact hoistContRel_push_return edit inFail hfailReach hnoShiftFail
          (hblkRow (by intro hc; cases hc)) hnotHeaderPrefix
          hmeta hpcS hpcT hvals (dsts := dsts) (by simp [hsds]) (by simp [htds]) hpres
  have hleft' : step runtime source s =
      ((enterCall (s.charge runtime 1).2 ⟨lay.proj.modAtom, pcS⟩ vals sm).prepend []).prepend
        (s.charge runtime 1).1 := by
    rw [hleft]; unfold callLocal
    simp only [State.charge, State.currentModule] at hmodS ⊢
    rw [hmodS]; cases enterCall _ _ _ _ <;> rfl
  have hright' : callLocal runtime t pcT vals tm =
      ((enterCall (t.charge runtime 1).2 ⟨lay.proj.modAtom, pcT⟩ vals tm).prepend []).prepend
        (t.charge runtime 1).1 := by
    unfold callLocal
    simp only [State.charge, State.currentModule] at hmodT ⊢
    rw [hmodT]; cases enterCall _ _ _ _ <;> rfl
  rw [hright']
  exact hoistStateRel_charged_entry runtime edit hproc
    (hoistProgram_calleeEntry lay htgt) hsaved hleft'

/-- Constructive `callExt` discharge for in-function calls (`.tail`, `.keep`, `.keepMany`). -/
theorem hoistInFunc_callExt_match (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {s t : State World}
    {m n : Nat} {vals : List FullVal} {sm tm : CallMode} {dsts : List ssa.ValId}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : sm ≠ .tail → ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hmode : match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ∃ d, dsts = [d] ∧
          sd = CoreToFullSsa.slot lay.proj.entryBlkS.params.val d ∧
          td = CoreToFullSsa.slot lay.proj.entryBlkT.params.val d ∧
          TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | .keepMany sds, .keepMany tds =>
        sds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) ∧
        tds = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) ∧
        ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | _, _ => False)
    (hleft : step runtime source s = callExt runtime source.exports source.funs s m n vals sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      s (callExt runtime target.exports target.funs t m n vals tm) := by
  have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
    cases st <;> rfl
  have hleft' : step runtime source s =
      ((invokeExport runtime source.exports source.funs (s.charge runtime 1).2 m n vals sm).prepend []).prepend
        (s.charge runtime 1).1 := by
    simpa only [callExt, hprependNil] using hleft
  have hright' : callExt runtime target.exports target.funs t m n vals tm =
      ((invokeExport runtime target.exports target.funs (t.charge runtime 1).2 m n vals tm).prepend []).prepend
        (t.charge runtime 1).1 := by
    simp only [callExt, hprependNil]
  rw [hright']
  exact hoistInFunc_invokeExport_match runtime lay hfailReach hnoShiftFail hblkRow hnotHeaderPrefix
    hmeta hproc hpcS hpcT hvals hmode hleft'

/-- Constructive `callFun` discharge for in-function calls (`.tail` and `.keep`). -/
theorem hoistInFunc_callFun_match (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {s t : State World}
    {fv : FullVal} {vals : List FullVal} {sm tm : CallMode} {dsts : List ssa.ValId}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : sm ≠ .tail → ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hmode : match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ∃ d, dsts = [d] ∧
          sd = CoreToFullSsa.slot lay.proj.entryBlkS.params.val d ∧
          td = CoreToFullSsa.slot lay.proj.entryBlkT.params.val d ∧
          TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | _, _ => False)
    (hleft : step runtime source s = callFun runtime source.exports source.funs s fv vals sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      s (callFun runtime target.exports target.funs t fv vals tm) := by
  have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
    cases st <;> rfl
  cases fv with
  | fn targetFun captures =>
    cases targetFun with
    | «local» m i a =>
      by_cases harity : vals.length = a
      · cases htgtFun : target.funs m i with
        | none =>
          have hsrcNone : source.funs m i = none := by
            cases found : source.funs m i with
            | none => rfl
            | some se =>
              obtain ⟨te, hte, _⟩ := lay.funsRelSrc m i se found
              rw [htgtFun] at hte
              cases hte
          simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, hsrcNone] at hleft
          simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, htgtFun]
          exact hoistInFunc_raise_prepend_match runtime edit hmeta hleft
        | some te =>
          by_cases hts : te.signature = ⟨a, captures.length⟩
          · obtain ⟨se, hsrcFun, hsig, hrel⟩ := lay.funsRel m i te htgtFun
            have hss : se.signature = ⟨a, captures.length⟩ := hsig.trans hts
            have hsaved : List.Forall₂
                (HoistContRel edit lay.proj.baseBefore lay.proj.baseAfter
                  lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
                (callStack s sm) (callStack t tm) := by
              cases sm with
              | tail =>
                cases tm with
                | tail => exact hmeta.2.1
                | keep _ => exact False.elim hmode
                | keepMany _ => exact False.elim hmode
              | keep sd =>
                cases tm with
                | tail => exact False.elim hmode
                | keep td =>
                  obtain ⟨d, _, hsd, htd, hpres⟩ := hmode
                  exact hoistContRel_push_return edit inFail hfailReach hnoShiftFail
                    (hblkRow (by intro hc; cases hc)) hnotHeaderPrefix
                    hmeta hpcS hpcT hvals (dsts := [d]) (by simp [hsd]) (by simp [htd])
                    (fun x hx => by cases List.mem_singleton.mp hx; exact hpres)
                | keepMany _ => exact False.elim hmode
              | keepMany _ => exact False.elim hmode
            have hrel' : HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
                lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
                m se.pc te.pc (vals ++ captures).length := by
              simpa only [hts, harity, List.length_append] using hrel
            exact hoistStateRel_callFun_match runtime edit hproc harity hsrcFun htgtFun hss hts
              (hoistProgram_calleeEntry lay hrel') hsaved hleft
          · obtain ⟨se, hsrcFun, hsig, _⟩ := lay.funsRel m i te htgtFun
            have hss : ¬ se.signature = ⟨a, captures.length⟩ := fun h => hts (hsig.symm.trans h)
            simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, hsrcFun, hss] at hleft
            simp only [callFun, harity, ne_eq, not_true_eq_false, ↓reduceIte, htgtFun, hts]
            exact hoistInFunc_raise_prepend_match runtime edit hmeta hleft
      · simp only [callFun, harity, ne_eq, not_false_eq_true, ↓reduceIte] at hleft ⊢
        exact hoistInFunc_raise_prepend_match runtime edit hmeta hleft
    | exported m n a =>
      by_cases harity : vals.length = a
      · simp only [callFun, harity, ↓reduceIte] at hleft ⊢
        exact hoistInFunc_invokeExport_match runtime lay hfailReach hnoShiftFail hblkRow hnotHeaderPrefix
          hmeta hproc hpcS hpcT hvals (dsts := dsts)
          (by cases sm <;> cases tm <;> first | exact hmode | exact False.elim hmode) hleft
      · simp only [callFun, harity, ↓reduceIte] at hleft ⊢
        exact hoistInFunc_raise_prepend_match runtime edit hmeta hleft
    | legacy _ =>
      simp only [callFun] at hleft ⊢
      exact hoistInFunc_raise_prepend_match runtime edit hmeta hleft
  | _ =>
    simp only [callFun] at hleft ⊢
    rw [← hprependNil ((t.charge runtime 1).2.raise _)]
    exact hoistInFunc_raise_prepend_match runtime edit hmeta
      (by simpa only [hprependNil, State.charge] using hleft)

/-- Constructive `apply` discharge for in-function calls (`.tail` and `.keep`). -/
theorem hoistInFunc_apply_match (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {s t : State World}
    {mv fv : FullVal} {vals : List FullVal} {sm tm : CallMode} {dsts : List ssa.ValId}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : sm ≠ .tail → ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hmode : match sm, tm with
      | .tail, .tail => True
      | .keep sd, .keep td =>
        ∃ d, dsts = [d] ∧
          sd = CoreToFullSsa.slot lay.proj.entryBlkS.params.val d ∧
          td = CoreToFullSsa.slot lay.proj.entryBlkT.params.val d ∧
          TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d
      | _, _ => False)
    (hleft : step runtime source s = apply runtime source.exports source.funs s mv fv vals sm) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      s (apply runtime target.exports target.funs t mv fv vals tm) := by
  have hprependNil : ∀ (st : TracedStep (State World)), st.prepend [] = st := fun st => by
    cases st <;> rfl
  cases mv with
  | atom m =>
    cases fv with
    | atom n =>
      simp only [apply] at hleft ⊢
      exact hoistInFunc_invokeExport_match runtime lay hfailReach hnoShiftFail hblkRow hnotHeaderPrefix
        hmeta hproc hpcS hpcT hvals (dsts := dsts)
        (by cases sm <;> cases tm <;> first | exact hmode | exact False.elim hmode) hleft
    | _ =>
      simp only [apply] at hleft ⊢
      rw [← hprependNil ((t.charge runtime 1).2.raise _)]
      exact hoistInFunc_raise_prepend_match runtime edit hmeta
        (by simpa only [hprependNil, State.charge] using hleft)
  | _ =>
    simp only [apply] at hleft ⊢
    rw [← hprependNil ((t.charge runtime 1).2.raise _)]
    exact hoistInFunc_raise_prepend_match runtime edit hmeta
      (by simpa only [hprependNil, State.charge] using hleft)

/-- Constructive `.RedsCheck` discharge for in-function control instructions (`main` and `failureRegion`). -/
theorem hoistInFunc_redsCheck_match (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row cost : Nat} {s t : State World}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hleft : step runtime source s =
      (let (trS, nextS) := s.charge runtime cost; .next trS nextS.advance)) :
    StrictMatchStep (step runtime source)
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout)
      s (let (trT, nextT) := t.charge runtime cost; .next trT nextT.advance) := by
  have hleft' : step runtime source s = .next (s.charge runtime cost).1 (s.charge runtime cost).2.advance := by
    simpa only using hleft
  change StrictMatchStep (step runtime source) _ s
    (.next (t.charge runtime cost).1 (t.charge runtime cost).2.advance)
  refine StrictMatchStep.of_one_step hleft' ?_ ?_
  · simp only [State.charge, charge_events_nil_zero]
  · have hpcS' : (s.charge runtime cost).2.advance.frame.point.pc =
        CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + (row + 1) := by
      simp only [State.charge, State.advance, State.atPc, hpcS, Nat.add_assoc]
    have hmeta' := (hmeta.charge runtime cost).advance
    obtain ⟨blk, hblkAt, hrowLt⟩ := hblkRow
    cases inFail with
    | false =>
      have hpcT' : (t.charge runtime cost).2.advance.frame.point.pc =
          CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
            (if b.val = h.val ∧ edit.index.val < row + 1 then row + 1 - 1 else row + 1) := by
        simp only [State.charge, State.advance, State.atPc, hpcT]
        by_cases hbh : b.val = h.val
        · have hgt := hnotHeaderPrefix hbh
          have hgt1 : edit.index.val < row + 1 := Nat.lt_succ_of_lt hgt
          simp only [hbh, hgt, hgt1, and_self, ↓reduceIte]
          omega
        · simp only [hbh, false_and, ↓reduceIte, Nat.add_assoc]
      have hboundsNext : HoistRowInBounds before h edit.index b.val (row + 1) :=
        ⟨⟨blk, hblkAt, Nat.succ_le_of_lt hrowLt⟩, fun hbh => Nat.lt_succ_of_lt (hnotHeaderPrefix hbh)⟩
      exact HoistStateRel.main b.val (row + 1) hboundsNext hmeta' hproc hpcS' hpcT' hvals
    | true =>
      have hne : b.val ≠ h.val := hnoShiftFail rfl
      have hpcT' : (t.charge runtime cost).2.advance.frame.point.pc =
          CoreToFullSsa.blockPc after lay.proj.baseAfter b.val + (row + 1) := by
        simp only [State.charge, State.advance, State.atPc, hpcT, hne, false_and, ↓reduceIte, Nat.add_assoc]
      exact HoistStateRel.failureRegion b (row + 1) ⟨blk, hblkAt, Nat.succ_le_of_lt hrowLt⟩
        (hfailReach rfl) hmeta' hproc hpcS' hpcT' hvals

private theorem list_mapM_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by cases Option.some.inj h; rfl
  | x :: xs, ys, h => by
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hxs] at h
      | some ys' =>
        simp only [List.mapM_cons, hx, hxs, Option.pure_def] at h
        cases Option.some.inj h
        simp [list_mapM_length f xs ys' hxs]

private theorem list_eq_of_getElem?_eq {α : Type} {xs ys : List α}
    (h : (fun i : Nat => xs[i]?) = (fun i : Nat => ys[i]?)) : xs = ys :=
  List.ext_getElem? (l₁ := xs) (l₂ := ys) (fun i => congrFun h i)

private theorem callLocal_vals_eq {runtime : Runtime World} {s : State World}
    {pc : Nat} {vals₁ vals₂ : List FullVal} {m : CallMode}
    (h : callLocal runtime s pc vals₁ m = callLocal runtime s pc vals₂ m) :
    vals₁ = vals₂ := by
  unfold callLocal enterCall at h
  cases m <;> simp only [State.charge, TracedStep.prepend] at h
  · exact list_eq_of_getElem?_eq (congrArg (fun st => st.frame.regs) (TracedStep.next.inj h).2)
  · exact list_eq_of_getElem?_eq (congrArg (fun st => st.frame.regs) (TracedStep.next.inj h).2)
  · exact list_eq_of_getElem?_eq (congrArg (fun st => st.frame.regs) (TracedStep.next.inj h).2)

private theorem callLocal_vals_length_eq {runtime : Runtime World} {source : Program}
    {s : State World} {ctS : Term} {pcS : Nat} {argsS : List Operand}
    {vals : List FullVal} {m : CallMode}
    (hcodeS : CoreToFullSsa.codeAt source s = some (.control ctS))
    (hterm : ctS = .callDirect pcS argsS m ∨ ∃ params, ctS = .callWorker pcS params argsS m)
    (hstepS : step runtime source s = callLocal runtime s pcS vals m) :
    vals.length = argsS.length := by
  have hstep' : execTerm runtime source s ctS = callLocal runtime s pcS vals m := by
    have hst : step runtime source s = execTerm runtime source s ctS := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck | some block => exec runtime source s block) = _
      rw [hcodeS]; rfl
    exact hst.symm.trans hstepS
  rcases hterm with rfl | ⟨params, rfl⟩
  · unfold execTerm at hstep'
    cases hread : argsS.mapM (Operand.read s.frame.regs) with
    | none =>
      simp only [hread] at hstep'
      unfold callLocal enterCall at hstep'
      cases m <;> simp [State.charge, TracedStep.prepend] at hstep'
    | some vals' =>
      simp only [hread] at hstep'
      have heq := callLocal_vals_eq hstep'
      subst heq
      exact list_mapM_length _ argsS vals' hread
  · unfold execTerm at hstep'
    cases hread : argsS.mapM (Operand.read s.frame.regs) with
    | none =>
      simp only [hread] at hstep'
      unfold callLocal enterCall at hstep'
      cases m <;> simp [State.charge, TracedStep.prepend] at hstep'
    | some vals' =>
      simp only [hread] at hstep'
      by_cases hacc : CallRep.acceptsAll params vals' = true
      · simp only [hacc, ↓reduceIte] at hstep'
        have heq := callLocal_vals_eq hstep'
        subst heq
        exact list_mapM_length _ argsS vals' hread
      · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hstep'
        unfold callLocal enterCall at hstep'
        cases m <;> simp [State.charge, TracedStep.prepend] at hstep'

/-- Constructively builds the ENTIRE `ControlInstrContinuations` bundle for ANY retained `.control`
instruction in `main` or `failureRegion` from `HoistExtProgramLayout` + static local-call target
agreement + static destination preservation! -/
theorem hoistInFunc_controlContinuations (runtime : Runtime World)
    {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {b : Usize} {row : Nat} {ins : ssa.SsaInstr} {ctS ctT : Term}
    {s t : State World}
    (hfailReach : inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) b)
    (hnoShiftFail : inFail = true → b.val ≠ h.val)
    (hblkRow : ∃ blk, before.blocks.val[b.val]? = some blk ∧ row < blk.instrs.val.length)
    (hnotHeaderPrefix : b.val = h.val → edit.index.val < row)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b.val + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
      (if b.val = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs)
    (hcodeS : CoreToFullSsa.codeAt source s = some (.control ctS))
    (hdestPres : ∀ dsts, InstrDests ins dsts →
      ∀ d ∈ dsts, d ≠ edit.result ∧ d ≠ edit.parameter)
    (hlocalTgt : ∀ (pcS pcT : Nat) (dsts : List ssa.ValId) (argsS argsT : List Operand),
      ((ctS = .callDirect pcS argsS (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val))) ∧
        ctT = .callDirect pcT argsT (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val)))) ∨
       (∃ params,
        ctS = .callWorker pcS params argsS (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val))) ∧
        ctT = .callWorker pcT params argsT (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val))))) →
      HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
        lay.proj.modAtom pcS pcT argsS.length) :
    ControlInstrContinuations runtime source target
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val ins ctS ctT
      (HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout) s t where
  onCallLocalKeepMany := fun pcS pcT dsts vals hdsts hterm hstepS _ => by
    have hpres : ∀ d ∈ dsts, TablePreservesDstExcept edit.rest (HoistExemptBy before edit inFail) d :=
      fun d hd => hoistProgram_tablePreservesDst lay (hdestPres dsts hdsts d hd).1 (hdestPres dsts hdsts d hd).2
    rcases hterm with ⟨argsS, argsT, hS, hT⟩ | ⟨params, argsS, argsT, hS, hT⟩
    · have hlen := callLocal_vals_length_eq hcodeS (Or.inl hS) hstepS
      have htgt := hlocalTgt pcS pcT dsts argsS argsT (Or.inl ⟨hS, hT⟩)
      rw [← hlen] at htgt
      exact hoistInFunc_callLocal_match runtime lay hfailReach hnoShiftFail (fun _ => hblkRow) hnotHeaderPrefix
        hmeta hproc hpcS hpcT hvals htgt (dsts := dsts) (by exact ⟨rfl, rfl, hpres⟩) hstepS
    · have hlen := callLocal_vals_length_eq hcodeS (Or.inr ⟨params, hS⟩) hstepS
      have htgt := hlocalTgt pcS pcT dsts argsS argsT (Or.inr ⟨params, hS, hT⟩)
      rw [← hlen] at htgt
      exact hoistInFunc_callLocal_match runtime lay hfailReach hnoShiftFail (fun _ => hblkRow) hnotHeaderPrefix
        hmeta hproc hpcS hpcT hvals htgt (dsts := dsts) (by exact ⟨rfl, rfl, hpres⟩) hstepS
  onCallExtKeepMany := fun modAtom funAtom dsts vals hdsts hstepS _ =>
    hoistInFunc_callExt_match runtime lay hfailReach hnoShiftFail (fun _ => hblkRow) hnotHeaderPrefix
      hmeta hproc hpcS hpcT hvals (dsts := dsts)
      (by exact ⟨rfl, rfl, fun d hd => hoistProgram_tablePreservesDst lay
        (hdestPres dsts hdsts d hd).1 (hdestPres dsts hdsts d hd).2⟩)
      hstepS
  onCallExtKeep := fun modAtom funAtom dst vals hdsts hstepS _ =>
    hoistInFunc_callExt_match runtime lay hfailReach hnoShiftFail (fun _ => hblkRow) hnotHeaderPrefix
      hmeta hproc hpcS hpcT hvals (dsts := [dst])
      (by exact ⟨dst, rfl, rfl, rfl, hoistProgram_tablePreservesDst lay
        (hdestPres [dst] hdsts dst (List.mem_cons_self ..)).1
        (hdestPres [dst] hdsts dst (List.mem_cons_self ..)).2⟩)
      hstepS
  onCallFunKeep := fun dst fv vals hdsts hstepS _ =>
    hoistInFunc_callFun_match runtime lay hfailReach hnoShiftFail (fun _ => hblkRow) hnotHeaderPrefix
      hmeta hproc hpcS hpcT hvals (dsts := [dst])
      (by exact ⟨dst, rfl, rfl, rfl, hoistProgram_tablePreservesDst lay
        (hdestPres [dst] hdsts dst (List.mem_cons_self ..)).1
        (hdestPres [dst] hdsts dst (List.mem_cons_self ..)).2⟩)
      hstepS
  onCallApplyKeep := fun dst mv fv vals hdsts hstepS _ =>
    hoistInFunc_apply_match runtime lay hfailReach hnoShiftFail (fun _ => hblkRow) hnotHeaderPrefix
      hmeta hproc hpcS hpcT hvals (dsts := [dst])
      (by exact ⟨dst, rfl, rfl, rfl, hoistProgram_tablePreservesDst lay
        (hdestPres [dst] hdsts dst (List.mem_cons_self ..)).1
        (hdestPres [dst] hdsts dst (List.mem_cons_self ..)).2⟩)
      hstepS
  onRedsCheck := fun cost _ hstepS _ =>
    hoistInFunc_redsCheck_match runtime lay hfailReach hnoShiftFail hblkRow hnotHeaderPrefix
      hmeta hproc hpcS hpcT hvals hstepS

/-! ### 3. Constructive Failure-Path `Segment` Builder (`hoistZero_build_failed_segment`) -/

private theorem foldl_write_read_ne (regs : RegFile) (s : Nat) :
    ∀ (pairs : List (Nat × FullVal)),
      (∀ p ∈ pairs, p.1 ≠ s) →
      (pairs.foldl (fun r (d, v) => r.write d v) regs) s = regs s
  | [], _ => rfl
  | (d, v) :: rest, hne => by
    simp only [List.foldl_cons]
    rw [foldl_write_read_ne (regs.write d v) s rest
      (fun p hp => hne p (List.mem_cons_of_mem _ hp))]
    have hd : d ≠ s := hne (d, v) (List.mem_cons_self ..)
    simp [RegFile.write, hd]

private theorem foldl_write_read_last (regs : RegFile) (s : Nat) (v : FullVal) :
    ∀ (pairs : List (Nat × FullVal)) (i : Nat) (hi : i < pairs.length),
      pairs[i]'hi = (s, v) →
      (∀ j (hj : j < pairs.length), i < j → (pairs[j]'hj).1 ≠ s) →
      (pairs.foldl (fun r (d, w) => r.write d w) regs) s = some v
  | [], i, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | (d, w) :: rest, 0, _, h0, hgt => by
    cases h0
    simp only [List.foldl_cons]
    rw [foldl_write_read_ne (regs.write s v) s rest]
    · simp [RegFile.write]
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      exact hgt (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
  | (d, w) :: rest, i + 1, hi, h0, hgt => by
    simp only [List.foldl_cons]
    exact foldl_write_read_last (regs.write d w) s v rest i (Nat.lt_of_succ_lt_succ hi) h0
      (fun j hj hlt => hgt (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hlt))

private theorem valuesExcept_failure_of_header_writes
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {inFail : Bool} {entryS entryT : List ssa.ValId} {rS rT : RegFile}
    {vals : List FullVal}
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail) entryS entryT rS rT) :
    ValuesExcept edit.rest (HoistExemptFailure before edit) entryS entryT
      (((edit.block.params.val.map (CoreToFullSsa.slot entryS)).zip vals).foldl
        (fun r (d, v) => r.write d v) rS) rT := by
  intro id hnotEx
  have hnotBy : ¬ HoistExemptBy before edit inFail id := by
    cases inFail with
    | false =>
      intro hex
      exact hnotEx (Or.inl hex)
    | true => exact hnotEx
  have hnotParam : id ∉ edit.block.params.val := fun hm =>
    hnotEx (Or.inr hm)
  have hnePairs : ∀ p ∈ (edit.block.params.val.map (CoreToFullSsa.slot entryS)).zip vals,
      p.1 ≠ CoreToFullSsa.slot entryS id := by
    intro p hp heq
    have hp1 : p.1 ∈ edit.block.params.val.map (CoreToFullSsa.slot entryS) :=
      (List.of_mem_zip hp).1
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hp1
    have hEqId : q = id := CoreToFullSsa.slot_injective entryS (hqEq.trans heq)
    subst hEqId
    exact hnotParam hq
  have hread : (CoreToFullSsa.operand entryS id).read
      (((edit.block.params.val.map (CoreToFullSsa.slot entryS)).zip vals).foldl
        (fun r (d, v) => r.write d v) rS) =
      (CoreToFullSsa.operand entryS id).read rS :=
    foldl_write_read_ne rS (CoreToFullSsa.slot entryS id) _ hnePairs
  rw [hread]
  exact hvals id hnotBy

private theorem edge_mapM_zip {regs : RegFile} :
    ∀ (dsts : List Nat) (ops : List Operand) (vals : List FullVal),
      dsts.length = ops.length →
      ops.mapM (Operand.read regs) = some vals →
      (dsts.zip ops).mapM (fun (dst, op) => (op.read regs).map (dst, ·)) = some (dsts.zip vals)
  | [], [], vals, _, hread => by
    cases Option.some.inj hread; rfl
  | d :: ds, o :: os, vals, hlen, hread => by
    cases ho : o.read regs with
    | none => simp [List.mapM_cons, ho] at hread
    | some v =>
      cases hos : os.mapM (Operand.read regs) with
      | none => simp [List.mapM_cons, ho, hos] at hread
      | some vs =>
        simp only [List.mapM_cons, ho, hos, Option.pure_def] at hread
        cases Option.some.inj hread
        have hrest := edge_mapM_zip ds os vs (Nat.succ.inj hlen) hos
        simp [List.zip_cons_cons, List.mapM_cons, ho, hrest]
  | [], _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, hlen, _ => by cases hlen

private theorem header_prefix_segment (runtime : Runtime World) {source : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat} {localBefore : ssa.FuncId → Option Nat}
    {linkBefore : CoreToFullSsa.Link} {arrS : Array Block}
    {entryBlkS : ssa.SsaBlock} {afterEntry : List ssa.ValId} {extLayout : Relocation}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hplacedS : ∀ off (hoff : off < arrS.size),
      (source.blocks before.mod_atom.val)[baseBefore + off]? = some (arrS[off]'hoff))
    (hentryS : before.blocks.val.head? = some entryBlkS)
    {t : State World} :
    ∀ (rem k : Nat), k + rem = edit.index.val →
      ∀ (s : State World),
        HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout s t →
        SameProcess s.process t.process →
        s.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + k →
        ∃ (costs : List Nat) (sEnd : State World),
          Segment runtime source s costs sEnd ∧
          sEnd.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + edit.index.val ∧
          sEnd.frame.regs = s.frame.regs ∧
          HoistFrameMeta edit baseBefore baseAfter entryBlkS.params.val afterEntry extLayout sEnd t ∧
          SameProcess sEnd.process t.process
  | 0, k, hsum, s, hmeta, hproc, hpcS => by
    have hk : k = edit.index.val := by omega
    subst hk
    exact ⟨[], s, .refl s, hpcS, rfl, hmeta, hproc⟩
  | rem + 1, k, hsum, s, hmeta, hproc, hpcS => by
    have hkLt : k < edit.index.val := by omega
    have hidxLt : edit.index.val < edit.block.instrs.val.length :=
      (List.getElem?_eq_some_iff.mp edit.start).1
    have hkS : k < edit.block.instrs.val.length := Nat.lt_trans hkLt hidxLt
    have hplaced' : ∀ off (hoff : off < arrS.size),
        (source.blocks s.currentModule)[baseBefore + off]? = some (arrS[off]'hoff) := by
      rw [hmeta.2.2.2.2.2]; exact hplacedS
    have hcodeS := codeAt_instr_of_function hfuncS hplaced' hentryS edit.atHeader hkS hpcS
    have hpref := (header_start_shape edit.selected).2 k (edit.block.instrs.val[k]'hkS) hkLt
      (by simpa only [BeamcProofs.Ssa.deref_val] using List.getElem?_eq_getElem hkS)
    rcases hpref with ⟨cost, hrc⟩ | ⟨line, hln⟩
    · rw [hrc] at hcodeS
      simp only [CoreToFullSsa.instr] at hcodeS
      let s1 := (s.charge runtime cost.val).2.advance
      have hstep : step runtime source s = .next (charge runtime.sliceReds s.process.reds cost.val).1 s1 := by
        change (match CoreToFullSsa.codeAt source s with
          | none => TracedStep.stuck | some block => exec runtime source s block) = _
        rw [hcodeS]; rfl
      have hcs : LiftCfgSimulation.ControlStep runtime source s cost.val s1 := ⟨hstep, rfl⟩
      have hpc1 : s1.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + (k + 1) := by
        simp only [s1, State.charge, State.advance, State.atPc, hpcS, Nat.add_assoc]
      obtain ⟨costs, sEnd, hseg, hpcEnd, hregsEnd, hmetaEnd, hprocEnd⟩ :=
        header_prefix_segment runtime edit hfuncS hplacedS hentryS rem (k + 1) (by omega) s1
          (hmeta.charge_left runtime cost.val) hproc hpc1
      exact ⟨cost.val :: costs, sEnd, .charge hcs hseg, hpcEnd, hregsEnd, hmetaEnd, hprocEnd⟩
    · rw [hln] at hcodeS
      simp only [CoreToFullSsa.instr] at hcodeS
      let s1 := s.advance
      have hstep : step runtime source s = .next [] s1 := by
        change (match CoreToFullSsa.codeAt source s with
          | none => TracedStep.stuck | some block => exec runtime source s block) = _
        rw [hcodeS]; rfl
      have hpc1 : s1.frame.point.pc = CoreToFullSsa.blockPc before baseBefore h.val + (k + 1) := by
        simp only [s1, State.advance, State.atPc, hpcS, Nat.add_assoc]
      obtain ⟨costs, sEnd, hseg, hpcEnd, hregsEnd, hmetaEnd, hprocEnd⟩ :=
        header_prefix_segment runtime edit hfuncS hplacedS hentryS rem (k + 1) (by omega) s1
          hmeta hproc hpc1
      exact ⟨costs, sEnd, .pure hstep rfl hseg, hpcEnd, hregsEnd, hmetaEnd, hprocEnd⟩

/-- **Constructive Failure-Path `Segment` + `StartAt` Builder (`hoistZero_build_failed_segment`):**
Given a plain predecessor `pred` with `blkS.term = .Jump (UScalar.cast .U32 h) args` and evaluated
jump arguments `vals` (matching `edit.block.params.val.length` with `vals[edit.position] = origVal`),
constructively executes:
1. the `Jump` from `(pred, blkS.instrs.val.length)` to `(h, 0)` (writing `vals` into
   `edit.block.params`, which preserves `ValuesExcept ... HoistExemptFailure` automatically!), and
2. every header prefix instruction `0 .. edit.index - 1` (`.RedsCheck` / `.Line` from
   `header_start_shape edit.selected`),
landing at `atHeader` with `StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail`,
`Segment runtime source s costs atHeader`, `old.input.read atHeader.frame.regs = some origVal`,
`HoistFrameMeta`, `SameProcess`, and `ValuesExcept ... HoistExemptFailure`! -/
theorem hoistZero_build_failed_segment (runtime : Runtime World) {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {inFail : Bool} {pred : Nat} {blkS : ssa.SsaBlock} {args : Specret.Values}
    {origArg : ssa.ValId} {origVal : FullVal} {vals : List FullVal} {s t : State World}
    (hblkS : before.blocks.val[pred]? = some blkS)
    (htermS : blkS.term = .Jump (UScalar.cast .U32 h) args)
    (hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val)
    (horigAt : args.val[edit.position.val]? = some origArg)
    (horigRead : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val origArg).read s.frame.regs = some origVal)
    (hargsRead : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM
      (Operand.read s.frame.regs) = some vals)
    (hlen : edit.block.params.val.length = args.val.length)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore pred + blkS.instrs.val.length)
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs) :
    ∃ (atHeader : State World) (costs : List Nat)
      (old : StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail),
      Segment runtime source s costs atHeader ∧
      old.input.read atHeader.frame.regs = some origVal ∧
      SameProcess atHeader.process t.process ∧
      HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout atHeader t ∧
      ValuesExcept edit.rest (HoistExemptFailure before edit)
        lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val atHeader.frame.regs t.frame.regs ∧
      old.base = lay.proj.baseBefore := by
  have hmodS : s.currentModule = lay.proj.modAtom := hmeta.2.2.2.2.2.trans lay.proj.modAtomEq.symm
  have hplacedS : ∀ off (hoff : off < lay.proj.arrS.size),
      (source.blocks s.currentModule)[lay.proj.baseBefore + off]? = some (lay.proj.arrS[off]'hoff) := by
    rw [hmodS]; exact lay.proj.placedS
  have hplacedMod : ∀ off (hoff : off < lay.proj.arrS.size),
      (source.blocks before.mod_atom.val)[lay.proj.baseBefore + off]? = some (lay.proj.arrS[off]'hoff) := by
    rw [← lay.proj.modAtomEq]; exact lay.proj.placedS
  have hvalsLen : vals.length = args.val.length := by
    have := list_mapM_length (Operand.read s.frame.regs)
      (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) vals hargsRead
    simpa [List.length_map] using this
  have hhdrAt : before.blocks.val[(UScalar.cast .U32 h : ssa.BlockId).val]? = some edit.block := by
    rw [hhCast]; exact edit.atHeader
  let jumpEdge : Edge := ⟨CoreToFullSsa.blockPc before lay.proj.baseBefore h.val,
    (edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip
      (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val))⟩
  have hcodeJump : CoreToFullSsa.codeAt source s =
      some (.control (.condBr (.constant (.bool true)) jumpEdge jumpEdge)) := by
    rw [codeAt_term_of_function lay.proj.funcS hplacedS lay.proj.entryS hblkS hpcS, htermS]
    have hzip : ((edit.block.params.val.zip args.val).map
        fun x => (CoreToFullSsa.slot lay.proj.entryBlkS.params.val x.1,
          CoreToFullSsa.operand lay.proj.entryBlkS.params.val x.2)) =
        (edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip
          (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) := by
      rw [List.zip_map]; rfl
    simp [CoreToFullSsa.term, CoreToFullSsa.edge, hhCast, edit.atHeader, hlen, jumpEdge, hzip]
  let regs0 : RegFile :=
    ((edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip vals).foldl
      (fun r (d, v) => r.write d v) s.frame.regs
  have hmapEdge := edge_mapM_zip
    (edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val))
    (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val))
    vals (by simp [hlen]) hargsRead
  have hjumpPc : CoreToFullSsa.blockPc before lay.proj.baseBefore h.val =
      CoreToFullSsa.blockPc before lay.proj.baseBefore h.val + 0 := (Nat.add_zero _).symm
  -- Step 1: Jump to `(h, 0)` (charging 1 if backward edge, 0 if forward edge)
  let tgtPc := CoreToFullSsa.blockPc before lay.proj.baseBefore h.val
  let s0 : State World :=
    if tgtPc ≤ s.frame.point.pc then
      ((s.withRegs regs0).charge runtime 1).2.atPc tgtPc
    else
      (s.withRegs regs0).atPc tgtPc
  have hpc0 : s0.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore h.val + 0 := by
    by_cases hback : tgtPc ≤ s.frame.point.pc <;>
      simp [s0, hback, State.charge, State.withRegs, State.atPc, tgtPc]
  have hregs0 : s0.frame.regs = regs0 := by
    by_cases hback : tgtPc ≤ s.frame.point.pc <;>
      simp [s0, hback, State.charge, State.withRegs, State.atPc]
  have hmeta0 : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s0 t := by
    by_cases hback : tgtPc ≤ s.frame.point.pc <;>
      simp only [s0, hback, ↓reduceIte]
    · exact hmeta.charge_left runtime 1
    · exact hmeta
  have hproc0 : SameProcess s0.process t.process := by
    by_cases hback : tgtPc ≤ s.frame.point.pc <;>
      simp only [s0, hback, ↓reduceIte]
    · exact hproc
    · exact hproc
  -- Step 2: Execute header prefix `0 .. edit.index - 1`
  obtain ⟨costsPref, atHeader, hsegPref, hpcEnd, hregsEnd, hmetaEnd, hprocEnd⟩ :=
    header_prefix_segment runtime edit lay.proj.funcS hplacedMod lay.proj.entryS
      edit.index.val 0 (Nat.zero_add _) s0 hmeta0 hproc0 hpc0
  -- Combine Step 1 + Step 2 into a single `Segment runtime source s costs atHeader`
  have hsegAll : ∃ costs, Segment runtime source s costs atHeader := by
    have hstepJump : step runtime source s = jump runtime (s.withRegs regs0) tgtPc := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck | some block => exec runtime source s block) = _
      rw [hcodeJump]
      change execEdge runtime s jumpEdge = _
      unfold execEdge
      simp only [jumpEdge, hmapEdge, regs0, tgtPc]
    by_cases hback : tgtPc ≤ s.frame.point.pc
    · have hcs : LiftCfgSimulation.ControlStep runtime source s 1 s0 := by
        refine ⟨?_, ?_⟩
        · rw [hstepJump]; unfold jump; simp [hback, s0, State.charge, State.withRegs, State.atPc]
        · simp [s0, hback, State.charge, State.withRegs, State.atPc]
      exact ⟨1 :: costsPref, .charge hcs hsegPref⟩
    · have hpure : step runtime source s = .next [] s0 := by
        rw [hstepJump]; unfold jump; simp [hback, s0, State.withRegs, State.atPc]
      have hreds : s.process.reds = s0.process.reds := by
        simp [s0, hback, State.withRegs, State.atPc]
      exact ⟨costsPref, .pure hpure hreds hsegPref⟩
  obtain ⟨costs, hseg⟩ := hsegAll
  -- Construct `StartAt` at `(h, edit.index)` identically to `hoistStateRel_removed_site`
  have hidxLt : edit.index.val < edit.block.instrs.val.length :=
    (List.getElem?_eq_some_iff.mp edit.start).1
  have hplacedEnd : ∀ off (hoff : off < lay.proj.arrS.size),
      (source.blocks atHeader.currentModule)[lay.proj.baseBefore + off]? = some (lay.proj.arrS[off]'hoff) := by
    rw [hmetaEnd.2.2.2.2.2]; exact hplacedMod
  have hcodeEnd := codeAt_instr_of_function lay.proj.funcS hplacedEnd lay.proj.entryS edit.atHeader hidxLt hpcEnd
  have hstartEq : edit.block.instrs.val[edit.index.val]'hidxLt =
      .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) :=
    Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans edit.start)
  rw [hstartEq] at hcodeEnd
  obtain ⟨⟨instr', hstart', ⟨dsts', args', fail', hins', hdstsLen', hargsLen'⟩⟩, _⟩ :=
    header_start_shape edit.selected
  have hsame : instr' = .Prim edit.dsts .BsStartMatch edit.args (some edit.fail) :=
    Option.some.inj (hstart'.symm.trans (by simpa only [BeamcProofs.Ssa.deref_val] using edit.start))
  rw [hsame] at hins'
  cases hins'
  have hdstsEq : edit.dsts.val = [edit.result] := by
    cases hd : edit.dsts.val with
    | nil => simp [hd] at hdstsLen'
    | cons d ds =>
      cases ds with
      | nil => have h0 := edit.dst; simp [hd] at h0; simp [h0]
      | cons _ _ => simp [hd] at hdstsLen'
  have hargsEq : edit.args.val = [edit.parameter] := by
    cases ha : edit.args.val with
    | nil => simp [ha] at hargsLen'
    | cons a argTail =>
      cases argTail with
      | nil => have h0 := edit.arg; simp [ha] at h0; simp [h0]
      | cons _ _ => simp [ha] at hargsLen'
  have hproj := start_projection lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.linkBefore
    lay.proj.failBlkAt lay.proj.failNoParams hdstsEq hargsEq
  rw [hproj] at hcodeEnd
  let old : StartAt source before atHeader h.val edit.index.val edit.result edit.parameter edit.fail :=
    ⟨lay.proj.baseBefore, lay.proj.entryBlkS.params.val, hpcEnd, hcodeEnd⟩
  -- Prove `old.input.read atHeader.frame.regs = some origVal`
  have hparamRead : old.input.read atHeader.frame.regs = some origVal := by
    obtain ⟨hposAt, hposLast⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simp only [BeamcProofs.Ssa.deref_val] at hposAt hposLast
    obtain ⟨hpidx, hparamAt⟩ := List.getElem?_eq_some_iff.mp hposAt
    have hvalsPos : vals[edit.position.val]? = some origVal := by
      -- Derive `vals[edit.position.val]? = some origVal` from `hargsRead` + `horigAt` + `horigRead`
      have hposArgs : edit.position.val < args.val.length := by omega
      have hposMap : edit.position.val < (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).length := by
        simpa [List.length_map] using hposArgs
      have hopAt : (args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val))[edit.position.val]'hposMap =
          CoreToFullSsa.operand lay.proj.entryBlkS.params.val origArg := by
        simp only [List.getElem_map]
        congr 1
        exact Option.some.inj ((List.getElem?_eq_getElem hposArgs).symm.trans horigAt)
      have hmemRead : ∀ (ops : List Operand) (vs : List FullVal) (i : Nat) (hi : i < ops.length),
          ops.mapM (Operand.read s.frame.regs) = some vs →
          (ops[i]'hi).read s.frame.regs = vs[i]? := by
        intro ops
        induction ops with
        | nil => intro _ _ hi _; exact absurd hi (Nat.not_lt_zero _)
        | cons o os ih =>
          intro vs i hi hm
          cases ho : o.read s.frame.regs with
          | none => simp [List.mapM_cons, ho] at hm
          | some v =>
            cases hos : os.mapM (Operand.read s.frame.regs) with
            | none => simp [List.mapM_cons, ho, hos] at hm
            | some vs' =>
              simp only [List.mapM_cons, ho, hos, Option.pure_def] at hm
              cases Option.some.inj hm
              cases i with
              | zero => simpa using ho
              | succ j => exact ih vs' j (Nat.lt_of_succ_lt_succ hi) hos
      have hEq := hmemRead _ vals edit.position.val hposMap hargsRead
      rw [hopAt, horigRead] at hEq
      exact hEq.symm
    have hzipLen : edit.position.val <
        ((edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip vals).length := by
      rw [List.length_zip, List.length_map, hlen, hvalsLen, Nat.min_self]
      omega
    have hzipAt : ((edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip vals)[edit.position.val]'hzipLen =
        (CoreToFullSsa.slot lay.proj.entryBlkS.params.val edit.parameter, origVal) := by
      simp only [List.getElem_zip, List.getElem_map, hparamAt]
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega : edit.position.val < vals.length)).symm.trans hvalsPos)
    have hzipLast : ∀ j (hj : j < ((edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip vals).length),
        edit.position.val < j →
        (((edit.block.params.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)).zip vals)[j]'hj).1 ≠
          CoreToFullSsa.slot lay.proj.entryBlkS.params.val edit.parameter := by
      intro j hj hgt heq
      have hjP : j < edit.block.params.val.length := by
        simp [List.length_zip, hlen, hvalsLen] at hj; omega
      simp only [List.getElem_zip, List.getElem_map] at heq
      have hEqParam : edit.block.params.val[j]'hjP = edit.parameter :=
        CoreToFullSsa.slot_injective _ heq
      exact hposLast j hgt ((List.getElem?_eq_getElem hjP).trans (congrArg some hEqParam))
    change (CoreToFullSsa.operand lay.proj.entryBlkS.params.val edit.parameter).read atHeader.frame.regs = some origVal
    rw [hregsEnd, hregs0]
    exact foldl_write_read_last s.frame.regs (CoreToFullSsa.slot lay.proj.entryBlkS.params.val edit.parameter)
      origVal _ edit.position.val hzipLen hzipAt hzipLast
  have hvalsFail : ValuesExcept edit.rest (HoistExemptFailure before edit)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val atHeader.frame.regs t.frame.regs := by
    rw [hregsEnd, hregs0]
    exact valuesExcept_failure_of_header_writes edit hvals
  exact ⟨atHeader, costs, old, hseg, hparamRead, hprocEnd, hmetaEnd, hvalsFail, rfl⟩

/-! ### 4. Pure Static In-Function Layout (`HoistFuncStaticLayout`) & Reachable Invariants -/

/-- Pure static per-plain-predecessor IR & projection record (ZERO state/step callbacks!). -/
structure HoistPlainPredStatic {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) (pred : Nat) where
  predU32 : U32
  predEq : predU32.val = pred
  neHeader : pred ≠ h.val
  arm : U32
  input : ssa.ValId
  original : ssa.SsaFunction
  inserted : ssa.SsaFunction
  oldFacts : opt.facts.Facts
  newFacts : opt.facts.Facts
  emitted : Emitted fi edit.fail predU32 arm edit.position original inserted oldFacts newFacts input
  renamedInput : ssa.ValId
  blkS : ssa.SsaBlock
  blkT : ssa.SsaBlock
  finalArgs : Specret.Values
  args : Specret.Values
  argsRewritten : Specret.Values
  tm' : ssa.SsaTerm
  us : Specret.Values
  ftS : Term
  ftT : Term
  blkSAt : before.blocks.val[pred]? = some blkS
  blkTAt : after.blocks.val[pred]? = some blkT
  origLenEq : emitted.original.instrs.val.length = blkS.instrs.val.length
  targetLenEq : blkT.instrs.val.length = blkS.instrs.val.length + 1
  finalArgument : finalArgs.val = [renamedInput]
  actual : blkT.instrs.val[emitted.original.instrs.val.length]? =
    some (.Prim emitted.dsts .BsStartMatch finalArgs (some edit.fail))
  argument : opt.ir.r input edit.rest = ok renamedInput
  inputNeParam : input ≠ edit.parameter
  inputInBounds : input.val < before.val_types.val.length
  inputNotHdrParam : (∀ bU : Usize, bU.val = pred → FailureReachable before h (UScalar.cast .Usize edit.fail) bU) →
    input ∉ edit.block.params.val
  check : PlainPredecessor before h predU32
  emittedDstsEq : emitted.dsts.val = [emitted.fresh]
  freshGeBefore : before.val_types.val.length ≤ emitted.fresh.val
  freshNeParam : emitted.fresh ≠ edit.parameter
  freshNeRes : emitted.fresh ≠ edit.result
  termS : blkS.term = .Jump (UScalar.cast .U32 h) args
  termT : blkT.term = tm'
  uses : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us
  lenArgs : edit.block.params.val.length = args.val.length
  lenRew : argsRewritten.val.length = args.val.length
  otherRew : ∀ j, j ≠ edit.position.val → argsRewritten.val[j]? = args.val[j]?
  pidxLt : edit.position.val < args.val.length
  origAt : args.val[edit.position.val]? = some input
  nmAt : argsRewritten.val[edit.position.val]? = some emitted.fresh
  subst : opt.ir.term_subst_uses (.Jump (UScalar.cast .U32 h) argsRewritten) edit.rest = ok tm'
  projS : CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blkS.term lay.proj.linkBefore = some ftS
  projT : CoreToFullSsa.term after lay.proj.baseAfter lay.proj.entryBlkT.params.val lay.proj.localAfter tm' lay.proj.linkAfter = some ftT
  usesNonExempt : ∀ (inFail : Bool),
    (inFail = true → ∀ bU : Usize, bU.val = pred → FailureReachable before h (UScalar.cast .Usize edit.fail) bU) →
    ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u

/-- Pure static classification of a single retained instruction at `(b, row)` (ZERO state callbacks!). -/
inductive HoistRetainedInstrStatic {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (bU : Usize) (row : Nat) (ins ins' : ssa.SsaInstr) : Prop where
  | prim {us : Specret.Values} {pbS pbT : PrimBlock} :
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.instr_subst_uses ins edit.rest = ok ins' →
      CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore = some (.prim pbS) →
      CoreToFullSsa.instr after lay.proj.baseAfter lay.proj.entryBlkT.params.val ins' lay.proj.linkAfter = some (.prim pbT) →
      pbS.op = pbT.op →
      (∀ (inFail : Bool),
        (inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) bU) →
        ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u) →
      (∀ dsts : List ssa.ValId,
        pbS.replacements = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) →
        pbT.replacements = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) →
        ∀ d ∈ dsts, d ≠ edit.result ∧ d ≠ edit.parameter) →
      (match pbS.failBlock, pbT.failBlock with
        | some pS, some pT =>
          ∃ (fb : Usize),
            (∃ failBlk, before.blocks.val[fb.val]? = some failBlk) ∧
            fb.val ≠ h.val ∧
            (FailureReachable before h (UScalar.cast .Usize edit.fail) bU →
              FailureReachable before h (UScalar.cast .Usize edit.fail) fb) ∧
            pS = CoreToFullSsa.blockPc before lay.proj.baseBefore fb.val ∧
            pT = CoreToFullSsa.blockPc after lay.proj.baseAfter fb.val
        | none, none => True
        | _, _ => False) →
      HoistRetainedInstrStatic lay bU row ins ins'
  | control {us : Specret.Values} {ctS ctT : Term} :
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      opt.ir.instr_subst_uses ins edit.rest = ok ins' →
      CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore = some (.control ctS) →
      CoreToFullSsa.instr after lay.proj.baseAfter lay.proj.entryBlkT.params.val ins' lay.proj.linkAfter = some (.control ctT) →
      (∀ (inFail : Bool),
        (inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) bU) →
        ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u) →
      (∀ dsts callee args s1,
        ins = .CallDirect dsts callee args none →
        ins' = .CallDirect dsts callee { slice := s1 } none →
        DirectCallKeepManyCompat lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val
          dsts.val args.val s1.val ctS ctT) →
      (∀ dsts, InstrDests ins dsts → ∀ d ∈ dsts, d ≠ edit.result ∧ d ≠ edit.parameter) →
      (∀ (pcS pcT : Nat) (dsts : List ssa.ValId) (argsS argsT : List Operand),
        ((ctS = .callDirect pcS argsS (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val))) ∧
          ctT = .callDirect pcT argsT (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val)))) ∨
         (∃ params,
          ctS = .callWorker pcS params argsS (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val))) ∧
          ctT = .callWorker pcT params argsT (.keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val))))) →
        HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
          lay.proj.modAtom pcS pcT argsS.length) →
      HoistRetainedInstrStatic lay bU row ins ins'

/-- Pure static classification of a non-plain-predecessor block terminator (ZERO state callbacks!). -/
structure HoistRetainedTermStatic {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (bU : Usize) (blkS blkT : ssa.SsaBlock) where
  rowLenEq : (if bU.val = h.val ∧ edit.index.val < blkS.instrs.val.length then
      blkS.instrs.val.length - 1 else blkS.instrs.val.length) = blkT.instrs.val.length
  us : Specret.Values
  ftS : Term
  ftT : Term
  uses : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us
  subst : opt.ir.term_subst_uses blkS.term edit.rest = ok blkT.term
  projS : CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blkS.term lay.proj.linkBefore = some ftS
  projT : CoreToFullSsa.term after lay.proj.baseAfter lay.proj.entryBlkT.params.val lay.proj.localAfter blkT.term lay.proj.linkAfter = some ftT
  usesNonExempt : ∀ (inFail : Bool),
    (inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) bU) →
    ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u
  directCompat : ∀ callee args s1,
    blkS.term = .TailCallDirect callee args →
    blkT.term = .TailCallDirect callee { slice := s1 } →
    DirectCallCompat lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val args.val s1.val ftS ftT
  jumpEdgeStatic : ∀ (dst : ssa.BlockId) (args : List ssa.ValId) (dstBlkS : ssa.SsaBlock),
    TermJumpEdge blkS.term dst args →
    before.blocks.val[dst.val]? = some dstBlkS →
    (FailureReachable before h (UScalar.cast .Usize edit.fail) bU →
      (UScalar.cast .Usize dst : Usize) ≠ h →
      ∃ succ, opt.cfg.block_succs before bU = ok succ ∧ dst ∈ succ.val) ∧
    (UScalar.cast .Usize dst : Usize).val = dst.val ∧
    (dst.val ≠ h.val → ∀ d ∈ dstBlkS.params.val, d ≠ edit.result ∧ d ≠ edit.parameter)
  tailLocalTarget : ∀ pcS pcT argsS argsT,
    ((ftS = .callDirect pcS argsS .tail ∧ ftT = .callDirect pcT argsT .tail) ∨
     (∃ params, ftS = .callWorker pcS params argsS .tail ∧ ftT = .callWorker pcT params argsT .tail)) →
    HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
      lay.proj.modAtom pcS pcT argsS.length

/-- Pure static per-block IR & projection record for every block `b < before.blocks.val.length`.
Indexed by `plainPred = stat.plainPreds b` so `onTerm` is ONLY required on non-plain-predecessor
blocks (`plainPred = none`). -/
structure HoistBlockStatic {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) (b : Nat)
    (plainPred : Option (HoistPlainPredStatic lay b)) where
  bU : Usize
  bUEq : bU.val = b
  blkS : ssa.SsaBlock
  blkT : ssa.SsaBlock
  blkSAt : before.blocks.val[b]? = some blkS
  blkTAt : after.blocks.val[b]? = some blkT
  onInstr : ∀ (row : Nat) (hrowS : row < blkS.instrs.val.length),
    (b = h.val → edit.index.val < row) →
    ∃ (hrowT : (if b = h.val ∧ edit.index.val < row then row - 1 else row) < blkT.instrs.val.length),
      HoistRetainedInstrStatic lay bU row (blkS.instrs.val[row]'hrowS)
        (blkT.instrs.val[if b = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT)
  onTerm : plainPred = none →
    HoistRetainedTermStatic lay bU blkS blkT

/-- **Pure Static In-Function Layout (`HoistFuncStaticLayout`):**
100% state-independent, step-independent, callback-free static IR/CFG/projection description
of a single `Hoist before after facts next fi h` edit inside `HoistExtProgramLayout`. -/
structure HoistFuncStaticLayout {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) where
  failCast : (UScalar.cast .Usize edit.fail : Usize).val = edit.fail.val
  hCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val
  resNotParam : edit.result ∉ edit.block.params.val
  plainPreds : (b : Nat) → Option (HoistPlainPredStatic lay b)
  blocks : (b : Nat) → b < before.blocks.val.length → HoistBlockStatic lay b (plainPreds b)

/-- Minimal reachable-state invariants (NOT per-step callbacks!):
1. `contextEdgeLive`: on every non-plain jump edge to header `h`, the `edit.position`-th evaluated
   argument is a live `.matchCtx addr` in `s.process.heap`;
2. `plainPredArgsReadable`: at a plain predecessor's `Jump h args` when `RejectsStart` holds on the
   hoisted input, all jump arguments `args` are defined in `s.frame.regs`.

(Row bounds `HoistRowInBounds` and plain-predecessor identity `HoistPredHoistedInfo` are now carried
inductively inside `HoistStateRel` / `HoistContRel` itself, with `(Operand.param 0).read = rfl`.) -/
structure HoistReachableInvariants (runtime : Runtime World) {source target : Program}
    (s₀ t₀ : State World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay) : Prop where
  contextEdgeLive : ∀ (b : Nat) (hb : b < before.blocks.val.length) (s t : State World)
    (dst : ssa.BlockId) (args : List ssa.ValId) (vals : List FullVal),
    PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    s.frame.point.modAtom = lay.proj.modAtom →
    s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b +
      (stat.blocks b hb).blkS.instrs.val.length →
    stat.plainPreds b = none →
    TermJumpEdge (stat.blocks b hb).blkS.term dst args →
    dst.val = h.val →
    (args.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM (Operand.read s.frame.regs) = some vals →
    (hlen : vals.length = edit.block.params.val.length) →
    ∃ (addr : Nat) (hpidx : edit.position.val < edit.block.params.val.length),
      s.process.heap[addr]?.isSome = true ∧
      vals[edit.position.val]'(hlen.symm ▸ hpidx) = .matchCtx addr
  plainPredArgsReadable : ∀ (pred : Nat) (pp : HoistPlainPredStatic lay pred)
    (origVal : FullVal) (s t : State World),
    PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    s.frame.point.modAtom = lay.proj.modAtom →
    stat.plainPreds pred = some pp →
    s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore pred + pp.blkS.instrs.val.length →
    (CoreToFullSsa.operand lay.proj.entryBlkS.params.val pp.input).read s.frame.regs = some origVal →
    RejectsStart t.process origVal →
    ∃ vals, (pp.args.val.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)).mapM
      (Operand.read s.frame.regs) = some vals

/-! ### 5. Zero-Callback End-to-End Assembly (`hoistZero_*`) -/

/-- **Zero-Callback, Zero-Invariant `onPredHoisted` Discharge (`hoistZero_onPredHoisted`):**
Discharges `HoistPredHoistedSite` purely statically from `HoistFuncStaticLayout` and
`HoistPredHoistedInfo` (carried inductively by `HoistStateRel.predHoisted`). -/
theorem hoistZero_onPredHoisted {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay)
    {inFail : Bool} {pred row : Nat} {origArg nm : ssa.ValId}
    (hinfo : HoistPredHoistedInfo edit inFail pred row origArg nm) :
    HoistPredHoistedSite source target edit lay.proj inFail pred row origArg nm := by
  obtain ⟨hfailReach, blkS, blkT, hblkSAt, hblkTAt, hrowS, ⟨args, htermS, horigAt⟩,
    ⟨dsts, fargs, hinsT, hdstsEq⟩⟩ := hinfo
  have hb : pred < before.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkSAt).1
  cases hpp : stat.plainPreds pred with
  | none =>
    exfalso
    let blkInfo := stat.blocks pred hb
    have hblkSEq : blkInfo.blkS = blkS := Option.some.inj (blkInfo.blkSAt.symm.trans hblkSAt)
    have hblkTEq : blkInfo.blkT = blkT := Option.some.inj (blkInfo.blkTAt.symm.trans hblkTAt)
    have hrowLenEq := (blkInfo.onTerm hpp).rowLenEq
    rw [hblkSEq, hblkTEq] at hrowLenEq
    have hltT : row < blkT.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsT).1
    rw [hrowS] at hltT
    split at hrowLenEq <;> omega
  | some pp =>
    have hblkSEq : pp.blkS = blkS := Option.some.inj (pp.blkSAt.symm.trans hblkSAt)
    have hblkTEq : pp.blkT = blkT := Option.some.inj (pp.blkTAt.symm.trans hblkTAt)
    have hrowPp : row = pp.blkS.instrs.val.length := hblkSEq ▸ hrowS
    have hargsEq : args = pp.args := by
      have ht := (hblkSEq ▸ pp.termS).symm.trans htermS
      cases ht
      rfl
    have horigEq : origArg = pp.input := by
      rw [hargsEq] at horigAt
      exact Option.some.inj (horigAt.symm.trans pp.origAt)
    have hnmEq : nm = pp.emitted.fresh := by
      have hinsPp : pp.blkT.instrs.val[row]? = some (.Prim pp.emitted.dsts .BsStartMatch pp.finalArgs (some edit.fail)) := by
        rw [hrowPp, ← pp.origLenEq]
        exact pp.actual
      rw [hblkTEq] at hinsPp
      have hprim := Option.some.inj (hinsT.symm.trans hinsPp)
      cases hprim
      have hlist := hdstsEq.symm.trans pp.emittedDstsEq
      exact (List.cons.inj hlist).1
    subst horigEq; subst hnmEq
    exact hoistProgram_predHoisted_of_plainPred lay
      pp.blkSAt pp.blkTAt hrowPp (hrowPp ▸ pp.targetLenEq.symm) pp.termS pp.termT pp.uses
      pp.lenRew pp.otherRew pp.pidxLt pp.origAt pp.nmAt pp.freshNeRes pp.subst
      pp.projS pp.projT (pp.usesNonExempt inFail hfailReach) stat.resNotParam stat.hCast

/-- **Zero-Callback Unified `onMain` / `onFailureRegion` Discharge (`hoistZero_onMainOrFailure`):**
Constructively dispatches EVERY in-function state in `main` (`inFail = false`) and `failureRegion`
(`inFail = true`) into `HoistMainOrFailureSite` with ZERO per-step callbacks! -/
theorem hoistZero_onMainOrFailure {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay stat)
    (inFail : Bool) (b row : Nat) (s t : State World)
    (hreached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
    (hbounds : HoistRowInBounds before h edit.index b row)
    (hfailReach : inFail = true → ∀ bU : Usize, bU.val = b →
      FailureReachable before h (UScalar.cast .Usize edit.fail) bU)
    (hmeta : HoistFrameMeta edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s t)
    (hproc : SameProcess s.process t.process)
    (hpcS : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore b + row)
    (hpcT : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b +
      (if b = h.val ∧ edit.index.val < row then row - 1 else row))
    (hvals : ValuesExcept edit.rest (HoistExemptBy before edit inFail)
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val s.frame.regs t.frame.regs) :
    ∃ (bU : Usize), bU.val = b ∧
      HoistMainOrFailureSite runtime source target edit lay.proj lay.extLayout inFail bU row s t := by
  obtain ⟨⟨blkB, hblkBAt, hrowLeB⟩, hnotPrefix⟩ := hbounds
  have hb : b < before.blocks.val.length := (List.getElem?_eq_some_iff.mp hblkBAt).1
  let blkInfo := stat.blocks b hb
  have hblkBEq : blkB = blkInfo.blkS := Option.some.inj (hblkBAt.symm.trans blkInfo.blkSAt)
  have hrowLe : row ≤ blkInfo.blkS.instrs.val.length := hblkBEq ▸ hrowLeB
  have hparam0 : (Operand.param 0).read s.frame.regs = (Operand.param 0).read t.frame.regs := rfl
  refine ⟨blkInfo.bU, blkInfo.bUEq, ?_⟩
  have hmodS : s.currentModule = lay.proj.modAtom := hmeta.2.2.2.2.2.trans lay.proj.modAtomEq.symm
  have hmodT : t.currentModule = lay.proj.modAtom := hmeta.1.symm.trans hmodS
  have hplacedS : ∀ off (hoff : off < lay.proj.arrS.size),
      (source.blocks s.currentModule)[lay.proj.baseBefore + off]? = some (lay.proj.arrS[off]'hoff) := by
    rw [hmodS]; exact lay.proj.placedS
  have hplacedT : ∀ off (hoff : off < lay.proj.arrT.size),
      (target.blocks t.currentModule)[lay.proj.baseAfter + off]? = some (lay.proj.arrT[off]'hoff) := by
    rw [hmodT]; exact lay.proj.placedT
  have hnoShiftFail : inFail = true → blkInfo.bU.val ≠ h.val := fun hf =>
    failureReachable_ne_header edit (hfailReach hf blkInfo.bU blkInfo.bUEq)
  by_cases hrowLt : row < blkInfo.blkS.instrs.val.length
  · -- Instruction row (`row < blkS.instrs.val.length`): retained `.prim` or `.control`
    obtain ⟨hrowT, hinstr⟩ := blkInfo.onInstr row hrowLt hnotPrefix
    have hblkSAtU : before.blocks.val[blkInfo.bU.val]? = some blkInfo.blkS := by
      rw [blkInfo.bUEq]; exact blkInfo.blkSAt
    have hblkTAtU : after.blocks.val[blkInfo.bU.val]? = some blkInfo.blkT := by
      rw [blkInfo.bUEq]; exact blkInfo.blkTAt
    have hrowTU : (if blkInfo.bU.val = h.val ∧ edit.index.val < row then row - 1 else row) <
        blkInfo.blkT.instrs.val.length := by
      rw [blkInfo.bUEq]; exact hrowT
    have hnotPrefixU : blkInfo.bU.val = h.val → edit.index.val < row := by
      rw [blkInfo.bUEq]; exact hnotPrefix
    cases hinstr with
    | @prim _ pbS pbT huses hsubst hprojS hprojT hop hexempt hdests hfail =>
      refine HoistMainOrFailureSite.retainedPrim hnoShiftFail
        hblkSAtU hblkTAtU hrowLt hrowTU rfl (by simp only [blkInfo.bUEq])
        hnotPrefixU huses hsubst hprojS hprojT hop
        (hexempt inFail (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq))
        (fun dsts hS hT d hd =>
          hoistProgram_tablePreservesDst lay (hdests dsts hS hT d hd).1 (hdests dsts hS hT d hd).2) ?_
      cases hfbS : pbS.failBlock with
      | none =>
        cases hfbT : pbT.failBlock with
        | none => trivial
        | some _ => simp [hfbS, hfbT] at hfail
      | some pS =>
        cases hfbT : pbT.failBlock with
        | none => simp [hfbS, hfbT] at hfail
        | some pT =>
          simp only [hfbS, hfbT] at hfail
          obtain ⟨fb, hfbBlk, hfbNeH, hfbReach, hpS, hpT⟩ := hfail
          refine ⟨fb, hfbBlk, hfbNeH, fun hf => hfbReach (hfailReach hf blkInfo.bU blkInfo.bUEq),
            hpS, hpT⟩
    | @control _ ctS _ huses hsubst hprojS hprojT hexempt hdirect hdestPres hlocalTgt =>
      have hcodeS : CoreToFullSsa.codeAt source s = some (.control ctS) := by
        rw [codeAt_instr_of_function lay.proj.funcS hplacedS lay.proj.entryS blkInfo.blkSAt hrowLt hpcS, hprojS]
      refine HoistMainOrFailureSite.retainedControl
        hblkSAtU hblkTAtU hrowLt hrowTU rfl (by simp only [blkInfo.bUEq])
        hnotPrefixU huses hsubst hprojS hprojT
        (hexempt inFail (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq))
        hdirect ?_
      exact hoistInFunc_controlContinuations runtime lay
        (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq) hnoShiftFail
        ⟨blkInfo.blkS, hblkSAtU, hrowLt⟩ hnotPrefixU hmeta hproc
        (by rw [blkInfo.bUEq]; exact hpcS) (by rw [blkInfo.bUEq]; exact hpcT) hvals hcodeS hdestPres hlocalTgt
  · -- Terminator row (`row = blkS.instrs.val.length`)
    have hrowEq : row = blkInfo.blkS.instrs.val.length := Nat.le_antisymm hrowLe (Nat.not_lt.mp hrowLt)
    rcases Option.eq_none_or_eq_some (stat.plainPreds b) with hpp | ⟨pp, hpp⟩
    swap
    · -- Plain predecessor: hoisted `BsStartMatch` at `(pred, row)` — split via `started_or_rejectsStart`!
      have hblkSEq : pp.blkS = blkInfo.blkS :=
        Option.some.inj (pp.blkSAt.symm.trans blkInfo.blkSAt)
      have hblkTEq : pp.blkT = blkInfo.blkT :=
        Option.some.inj (pp.blkTAt.symm.trans blkInfo.blkTAt)
      have hrowPp : row = pp.blkS.instrs.val.length := hblkSEq ▸ hrowEq
      have hrowOrig : pp.emitted.original.instrs.val.length = row :=
        pp.origLenEq.trans hrowPp.symm
      have hrowLtT : row < pp.blkT.instrs.val.length := by
        rw [pp.targetLenEq, hrowPp]; exact Nat.lt_succ_self _
      have hpcTPlain : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b + row := by
        simpa only [pp.neHeader, false_and, ↓reduceIte] using hpcT
      have hcodeTStart : CoreToFullSsa.codeAt target t =
          some (.prim ⟨.bsStartMatch,
            [CoreToFullSsa.operand lay.proj.entryBlkT.params.val pp.renamedInput],
            [CoreToFullSsa.slot lay.proj.entryBlkT.params.val pp.emitted.fresh],
            some (CoreToFullSsa.blockPc after lay.proj.baseAfter edit.fail.val)⟩) := by
        rw [codeAt_instr_of_function lay.proj.funcT hplacedT lay.proj.entryT pp.blkTAt hrowLtT hpcTPlain]
        have hinsAt : pp.blkT.instrs.val[row]'hrowLtT =
            .Prim pp.emitted.dsts .BsStartMatch pp.finalArgs (some edit.fail) :=
          Option.some.inj ((List.getElem?_eq_getElem hrowLtT).symm.trans (hrowOrig ▸ pp.actual))
        rw [hinsAt]
        obtain ⟨failBlkT, hfailBlkT, hfailParamsT⟩ :=
          lay.proj.blkParamsEq edit.fail lay.proj.failBlk lay.proj.failBlkAt
        have hfailNoT : failBlkT.params.val = [] := by
          rw [hfailParamsT]; exact lay.proj.failNoParams
        exact start_projection lay.proj.baseAfter lay.proj.entryBlkT.params.val lay.proj.linkAfter
          hfailBlkT hfailNoT pp.emittedDstsEq pp.finalArgument
      let startAtT : StartAt target after t pp.predU32.val pp.emitted.original.instrs.val.length
          pp.emitted.fresh pp.renamedInput edit.fail :=
        ⟨lay.proj.baseAfter, lay.proj.entryBlkT.params.val,
          by rw [pp.predEq, hrowOrig]; exact hpcTPlain, hcodeTStart⟩
      let insRow : InsertedAt target t edit :=
        ⟨pp.predU32, pp.arm, pp.input, pp.original, pp.inserted, pp.oldFacts, pp.newFacts,
          pp.emitted, pp.renamedInput, pp.blkT, pp.finalArgs,
          by rw [pp.predEq]; exact pp.blkTAt, pp.finalArgument, pp.actual, pp.argument, pp.check, startAtT⟩
      -- Read `insRow.start.input` in `t.frame.regs` (if `none`, `t` is `.stuck`!)
      cases hreadT : insRow.start.input.read t.frame.regs with
      | none =>
        refine HoistMainOrFailureSite.stuck ?_
        change (match CoreToFullSsa.codeAt target t with
          | none => TracedStep.stuck | some block => exec runtime target t block) = TracedStep.stuck
        rw [hcodeTStart]
        change execPrim runtime t ⟨.bsStartMatch, [insRow.start.input], _, _⟩ = TracedStep.stuck
        simp [execPrim, hreadT]
      | some origVal =>
        -- Derive `origArg` read in `s.frame.regs` = `some origVal` from `hvals`
        have hinputNotEx : ¬ HoistExemptBy before edit inFail pp.input := by
          cases inFail with
          | false =>
            intro hex
            simp only [HoistExemptBy, HoistExemptMain] at hex
            rcases hex with h1 | h2
            · exact pp.inputNeParam h1
            · exact Nat.not_le_of_lt pp.inputInBounds h2
          | true =>
            intro hex
            simp only [HoistExemptBy, HoistExemptFailure, HoistExemptMain] at hex
            rcases hex with (h1 | h2) | h3
            · exact pp.inputNeParam h1
            · exact Nat.not_le_of_lt pp.inputInBounds h2
            · exact pp.inputNotHdrParam (hfailReach rfl) h3
        have hrenamedEq : pp.renamedInput = edit.rest.val[pp.input.val]?.getD pp.input :=
          Result.ok_injective (pp.argument.symm.trans (RewriteSubst.lookup edit.rest pp.input))
        have hreadS : (CoreToFullSsa.operand lay.proj.entryBlkS.params.val insRow.input).read s.frame.regs =
            some origVal := by
          have hv := hvals pp.input hinputNotEx
          change (CoreToFullSsa.operand lay.proj.entryBlkS.params.val pp.input).read s.frame.regs = some origVal
          rw [hv, ← hrenamedEq]
          exact hreadT
        have hfreshNonEx : ∀ id, ¬ HoistExemptBy before edit inFail id →
            edit.rest.val[id.val]?.getD id ≠ insRow.emitted.fresh := by
          intro id hnotEx
          have hidLt : id.val < before.val_types.val.length := by
            by_contra hge
            have hmain : HoistExemptMain before edit id := Or.inr (Nat.le_of_not_lt hge)
            cases inFail with
            | false => exact hnotEx hmain
            | true => exact hnotEx (Or.inl hmain)
          by_cases hres : id = edit.result
          · subst hres
            rw [lay.proj.mapRes]
            exact pp.freshNeParam.symm
          · rw [lay.restOther id hres]
            intro hEq
            have hle := pp.freshGeBefore
            rw [← hEq] at hle
            exact Nat.not_lt_of_ge hle hidLt
        rcases started_or_rejectsStart t.process origVal with ⟨addr, proc', hst⟩ | hrej
        · have hinfo : HoistPredHoistedInfo edit inFail blkInfo.bU.val row insRow.input insRow.emitted.fresh := by
            refine ⟨by rw [blkInfo.bUEq]; exact hfailReach, pp.blkS, pp.blkT,
              by rw [blkInfo.bUEq]; exact pp.blkSAt, by rw [blkInfo.bUEq]; exact pp.blkTAt,
              hrowPp, ⟨pp.args, pp.termS, pp.origAt⟩,
              ⟨pp.emitted.dsts, pp.finalArgs, by rw [← hrowOrig]; exact pp.actual, pp.emittedDstsEq⟩⟩
          have hnotIns : ¬ Nonempty (InsertedAt target
              (startState t insRow.start.dstSlot addr proc') edit) := by
            rintro ⟨r'⟩
            have hpcT' : (startState t insRow.start.dstSlot addr proc').frame.point.pc =
                CoreToFullSsa.blockPc after lay.proj.baseAfter b + pp.blkT.instrs.val.length := by
              have hcond : ¬ (b = h.val ∧ edit.index.val < row) := fun ⟨h1, _⟩ => pp.neHeader h1
              have hpcT0 : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b + row := by
                simpa only [hcond, ↓reduceIte] using hpcT
              simp only [startState, State.withRegs, State.advance, State.atPc, hpcT0, pp.targetLenEq, hrowPp]
              omega
            have hplacedT' : ∀ off (hoff : off < lay.proj.arrT.size),
                (target.blocks (startState t insRow.start.dstSlot addr proc').currentModule)[lay.proj.baseAfter + off]? =
                  some (lay.proj.arrT[off]'hoff) := hplacedT
            have hcodeT' := codeAt_term_of_function lay.proj.funcT hplacedT' lay.proj.entryT pp.blkTAt hpcT'
            rw [r'.start.code] at hcodeT'
            have hmap := Option.map_eq_some_iff.mp hcodeT'.symm
            obtain ⟨_, _, hcontra⟩ := hmap
            cases hcontra
          exact HoistMainOrFailureSite.inserted insRow (pp.predEq.trans blkInfo.bUEq.symm)
            hrowOrig rfl rfl (fun hEq => absurd (blkInfo.bUEq.symm.trans hEq) pp.neHeader)
            hreadT hreadS hfreshNonEx hst hinfo hnotIns
        · obtain ⟨vals, hargsRead⟩ :=
            inv.plainPredArgsReadable b pp origVal s t hreached hmodS hpp (hrowPp ▸ hpcS) hreadS hrej
          obtain ⟨atHeader, costs, old, hseg, holdRead, hprocEnd, hmetaEnd, hvalsFail, holdBase⟩ :=
            hoistZero_build_failed_segment runtime lay pp.blkSAt pp.termS stat.hCast
              pp.origAt hreadS hargsRead pp.lenArgs hmeta hproc (hrowPp ▸ hpcS) hvals
          have hrejEnd : RejectsStart atHeader.process origVal :=
            hrej.same_heap (congrArg Process.heap hprocEnd).symm
          exact HoistMainOrFailureSite.failed old insRow hseg holdRead hreadT hrejEnd
            hprocEnd hmetaEnd hvalsFail holdBase rfl stat.failCast
    · -- Non-plain-predecessor terminator: retained terminator!
      let htermStat := blkInfo.onTerm hpp
      have hblkSAtU : before.blocks.val[blkInfo.bU.val]? = some blkInfo.blkS := by
        rw [blkInfo.bUEq]; exact blkInfo.blkSAt
      have hblkTAtU : after.blocks.val[blkInfo.bU.val]? = some blkInfo.blkT := by
        rw [blkInfo.bUEq]; exact blkInfo.blkTAt
      have hcodeS : CoreToFullSsa.codeAt source s = some (.control htermStat.ftS) := by
        rw [codeAt_term_of_function lay.proj.funcS hplacedS lay.proj.entryS blkInfo.blkSAt (hrowEq ▸ hpcS),
          htermStat.projS]
        rfl
      have hpcSU : s.frame.point.pc = CoreToFullSsa.blockPc before lay.proj.baseBefore blkInfo.bU.val + row := by
        rw [blkInfo.bUEq]; exact hpcS
      have hpcTU : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter blkInfo.bU.val +
          (if blkInfo.bU.val = h.val ∧ edit.index.val < row then row - 1 else row) := by
        rw [blkInfo.bUEq]; exact hpcT
      have hnotPrefixU : blkInfo.bU.val = h.val → edit.index.val < row := by
        rw [blkInfo.bUEq]; exact hnotPrefix
      refine HoistMainOrFailureSite.retainedTerm
        hblkSAtU hblkTAtU
        hrowEq (by rw [hrowEq]; exact htermStat.rowLenEq) rfl
        htermStat.uses htermStat.subst htermStat.projS htermStat.projT
        (htermStat.usesNonExempt inFail (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq))
        hparam0
        htermStat.directCompat ?_ ?_ ?_ ?_ ?_
      · -- Jump edges
        intro dst args dstBlkS vals hedge hdstS hlen hreadS
        obtain ⟨hsucc, hcast, hnonHdr⟩ := htermStat.jumpEdgeStatic dst args dstBlkS hedge hdstS
        refine ⟨fun hf hne => hsucc (hfailReach hf blkInfo.bU blkInfo.bUEq) hne, hcast,
          fun hne d hd => hoistProgram_tablePreservesDst lay (hnonHdr hne d hd).1 (hnonHdr hne d hd).2,
          fun hEq => ?_⟩
        have hdstEq : dstBlkS = edit.block := Option.some.inj (hdstS.symm.trans (hEq ▸ edit.atHeader))
        subst hdstEq
        obtain ⟨addr, hpidx, hlive, hvalAt⟩ :=
          inv.contextEdgeLive b hb s t dst args vals hreached hmodS (hrowEq ▸ hpcS) hpp hedge hEq hreadS hlen
        obtain ⟨hposAt, hposLast⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
        simp only [BeamcProofs.Ssa.deref_val] at hposAt hposLast
        obtain ⟨_, hparamAt⟩ := List.getElem?_eq_some_iff.mp hposAt
        refine ⟨addr, hpidx, rfl, hlive, hparamAt,
          fun j hj hgt heq => hposLast j hgt ((List.getElem?_eq_getElem hj).trans (congrArg some heq)),
          fun j hj _ hneParam => hoistProgram_tablePreservesDst lay
            (fun heq => stat.resNotParam (heq ▸ List.getElem_mem hj)) hneParam,
          hoistProgram_paramNotAliased_prefix lay, hvalAt⟩
      · -- Tail callLocal
        intro pcS pcT vals hterm hstepS
        rcases hterm with ⟨argsS, argsT, hS, hT⟩ | ⟨params, argsS, argsT, hS, hT⟩
        · have hlen := callLocal_vals_length_eq hcodeS (Or.inl hS) hstepS
          have htgt := htermStat.tailLocalTarget pcS pcT argsS argsT (Or.inl ⟨hS, hT⟩)
          rw [← hlen] at htgt
          exact hoistInFunc_callLocal_match runtime lay
            (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq) hnoShiftFail (fun hc => absurd rfl hc)
            hnotPrefixU hmeta hproc hpcSU hpcTU hvals htgt (dsts := []) trivial hstepS
        · have hlen := callLocal_vals_length_eq hcodeS (Or.inr ⟨params, hS⟩) hstepS
          have htgt := htermStat.tailLocalTarget pcS pcT argsS argsT (Or.inr ⟨params, hS, hT⟩)
          rw [← hlen] at htgt
          exact hoistInFunc_callLocal_match runtime lay
            (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq) hnoShiftFail (fun hc => absurd rfl hc)
            hnotPrefixU hmeta hproc hpcSU hpcTU hvals htgt (dsts := []) trivial hstepS
      · -- Tail callExt
        intro modAtom funAtom vals hstepS
        exact hoistInFunc_callExt_match runtime lay
          (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq) hnoShiftFail (fun hc => absurd rfl hc)
          hnotPrefixU hmeta hproc hpcSU hpcTU hvals (dsts := []) trivial hstepS
      · -- Tail callFun
        intro fv vals hstepS
        exact hoistInFunc_callFun_match runtime lay
          (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq) hnoShiftFail (fun hc => absurd rfl hc)
          hnotPrefixU hmeta hproc hpcSU hpcTU hvals (dsts := []) trivial hstepS
      · -- Tail apply
        intro mv fv vals hstepS
        exact hoistInFunc_apply_match runtime lay
          (fun hf => hfailReach hf blkInfo.bU blkInfo.bUEq) hnoShiftFail (fun hc => absurd rfl hc)
          hnotPrefixU hmeta hproc hpcSU hpcTU hvals (dsts := []) trivial hstepS

/-- **Complete Zero-Callback `HoistInFunctionCallbacks` (`hoistZero_callbacks`):**
Instantiates all 3 remaining in-function callbacks (`onMain`, `onPredHoisted`, `onFailureRegion`)
constructively from `HoistExtProgramLayout` + `HoistFuncStaticLayout` + `HoistReachableInvariants`. -/
theorem hoistZero_callbacks {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay stat) :
    HoistInFunctionCallbacks runtime source target s₀ t₀ lay where
  onMain := fun b row s t hreached hbounds hmeta hproc hpcS hpcT hvals =>
    hoistZero_onMainOrFailure lay stat inv false b row s t hreached hbounds
      (fun hf => by cases hf) hmeta hproc hpcS hpcT hvals
  onPredHoisted := fun _ _ _ _ _ _ _ _ _ _ _ hinfo _ _ _ _ _ _ _ _ =>
    hoistZero_onPredHoisted lay stat hinfo
  onFailureRegion := fun b row s t hreached hblkRow hreach hmeta hproc hpcS hpcT hvals => by
    have hneH := failureReachable_ne_header edit hreach
    have hpcT' : t.frame.point.pc = CoreToFullSsa.blockPc after lay.proj.baseAfter b.val +
        (if b.val = h.val ∧ edit.index.val < row then row - 1 else row) := by
      simpa only [hneH, false_and, ↓reduceIte] using hpcT
    have hbounds : HoistRowInBounds before h edit.index b.val row :=
      ⟨hblkRow, fun hEq => absurd hEq hneH⟩
    obtain ⟨bU, hbU, hsite⟩ :=
      hoistZero_onMainOrFailure lay stat inv true b.val row s t hreached hbounds
        (fun _ bU' hbU' => UScalar.eq_of_val_eq hbU' ▸ hreach) hmeta hproc hpcS hpcT' hvals
    have hEq : bU = b := UScalar.eq_of_val_eq hbU
    subst hEq
    exact ⟨hneH, hsite⟩

/-- **100% Zero-Callback `WholeFunctionLink` (`hoistZero_wholeFunctionLink`):**
Builds the complete 5-constructor `WholeFunctionLink` with ZERO per-step callbacks across all 5 phases! -/
def hoistZero_wholeFunctionLink {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay stat)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    WholeFunctionLink runtime source target s₀ t₀ edit hsole :=
  hoistProgram_wholeFunctionLink hsole lay hentry (hoistZero_callbacks lay stat inv)

/-- **100% Zero-Callback `Linked` Certificate (`hoistZero_toLinked`).** -/
def hoistZero_toLinked {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay stat)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    Linked runtime source target s₀ t₀ edit :=
  (hoistZero_wholeFunctionLink hsole lay stat inv hentry).toLinked

/-- **100% Zero-Callback End-to-End `Refines` Theorem (`hoistZero_refines`):**
Derives `Refines runtime source target s₀ t₀` with ZERO per-step callbacks on any general
`CoreToFullSsa.program`! -/
theorem hoistZero_refines {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (stat : HoistFuncStaticLayout lay)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay stat)
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    Refines runtime source target s₀ t₀ :=
  hoistProgram_refines hsole lay hentry (hoistZero_callbacks lay stat inv)

/-- **100% Zero-Callback Multi-Edit Loop End-to-End `semantic_refinement_ext` (`hoistZero_semantic_refinement_ext`):**
Directly wires `hoistZero_callbacks` into `hoistStateRel_semantic_refinement_ext` for the entire
multi-edit `BsmExt.opt.bsm.hoist_starts` loop on general `CoreToFullSsa.program`! -/
theorem hoistZero_semantic_refinement_ext (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (evidence : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h),
      SoleUseAtStart f h edit.index edit.parameter →
      HasContextEdge f edit.position edit.marks edit.incoming →
      ∃ (lay : HoistExtProgramLayout (program f) (program g) edit)
        (stat : HoistFuncStaticLayout lay),
        HoistReachableInvariants runtime (entry f) (entry g) lay stat ∧
        HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
          (entry f) (entry g)) :
    Refines runtime (program before) (program after) (entry before) (entry after) :=
  hoistStateRel_semantic_refinement_ext runtime run program entry fun edit hsole hctx => by
    obtain ⟨lay, stat, inv, hentry⟩ := evidence edit hsole hctx
    exact ⟨{
      sourceCore := lay.sourceCore
      targetCore := lay.targetCore
      sourceFunction := lay.sourceFunction
      targetFunction := lay.targetFunction
      external := lay.external
      sourceProjection := lay.sourceProjection
      targetProjection := lay.targetProjection
      proj := lay.proj
      extLayout := lay.extLayout
      entry := hentry
      onMain := (hoistZero_callbacks lay stat inv).onMain
      onPredHoisted := (hoistZero_callbacks lay stat inv).onPredHoisted
      onFailureRegion := (hoistZero_callbacks lay stat inv).onFailureRegion
      onExternal := fun s t _ hframe _ hproc => hoistProgram_onExternal runtime lay s t hframe hproc
    }⟩

end BeamcProofs.Opt.Extracted.Bsm
