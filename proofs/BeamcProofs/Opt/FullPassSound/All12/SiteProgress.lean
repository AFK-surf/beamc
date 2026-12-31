import BeamcProofs.Opt.FullPassSound.All12.MatchProgress
import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Opt.Extracted.MergeBlocks
import BeamcProofs.Opt.Extracted.SinkSimulation
import BeamcProofs.Opt.Extracted.NativeTco
import BeamcProofs.Opt.Extracted.CanonCmpsRefinement
import BeamcProofs.Opt.Extracted.InlineRefinement
import BeamcProofs.Opt.Extracted.SpecretRefinement

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa
open Opt.Extracted
open Sim.BeamToSsa.FullTrace (reductionMachine schedulerObs)
open Mach (QuietRun)

section ProgramSiteLockstep

private theorem charge_erase_eq {World : Type} (runtime : Runtime World) (reds cost : Nat) :
    eraseInternalEvents (Spec.charge runtime.sliceReds reds cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [Spec.yieldTrace, eraseInternalEvents]

private theorem jump_one_step {World : Type} (runtime : Runtime World) (s : State World) (pc : Nat) :
    ∃ trace next,
      jump runtime s pc = .next trace next ∧
      eraseInternalEvents trace = [] ∧
      next.frame = (s.atPc pc).frame ∧
      next.stack = s.stack ∧
      ProgramSimulation.SameProcess next.process s.process := by
  unfold jump
  by_cases back : pc ≤ s.frame.point.pc
  · refine ⟨(s.charge runtime 1).1, (s.charge runtime 1).2.atPc pc, ?_, ?_, rfl, rfl, rfl⟩
    · simp only [back, ↓reduceIte]
    · exact charge_erase_eq runtime s.process.reds 1
  · refine ⟨[], s.atPc pc, ?_, rfl, rfl, rfl, rfl⟩
    simp only [back, ↓reduceIte]

private theorem enterCall_one_step {World : Type} {layout : ProgramSimulation.Relocation}
    (runtime : Runtime World) {s t : State World}
    (related : ProgramSimulation.StateAgreement layout s t)
    {sourcePoint targetPoint : Point} {args : List FullVal} {sm tm : CallMode}
    (entry : ProgramSimulation.FrameAgreement layout
      ⟨sourcePoint, fun i => args[i]?, [], none⟩
      ⟨targetPoint, fun i => args[i]?, [], none⟩)
    (saved : List.Forall₂ (ProgramSimulation.ContinuationAgreement layout)
      (ProgramSimulation.callStack s sm) (ProgramSimulation.callStack t tm)) :
    ∃ st tt sn tn,
      TracedStep.prepend (s.charge runtime 1).1
        (enterCall (s.charge runtime 1).2 sourcePoint args sm) = .next st sn ∧
      TracedStep.prepend (t.charge runtime 1).1
        (enterCall (t.charge runtime 1).2 targetPoint args tm) = .next tt tn ∧
      eraseInternalEvents st = eraseInternalEvents tt ∧
      ProgramSimulation.StateAgreement layout sn tn := by
  have enterS : ∃ sn, enterCall (s.charge runtime 1).2 sourcePoint args sm = .next [] sn ∧
      sn.frame = ⟨sourcePoint, fun i => args[i]?, [], none⟩ ∧
      sn.stack = ProgramSimulation.callStack s sm ∧
      ProgramSimulation.SameProcess sn.process s.process := by
    cases sm with
    | tail => exact ⟨_, rfl, rfl, rfl, rfl⟩
    | keep dst => exact ⟨_, rfl, rfl, rfl, rfl⟩
    | keepMany dsts => exact ⟨_, rfl, rfl, rfl, rfl⟩
  have enterT : ∃ tn, enterCall (t.charge runtime 1).2 targetPoint args tm = .next [] tn ∧
      tn.frame = ⟨targetPoint, fun i => args[i]?, [], none⟩ ∧
      tn.stack = ProgramSimulation.callStack t tm ∧
      ProgramSimulation.SameProcess tn.process t.process := by
    cases tm with
    | tail => exact ⟨_, rfl, rfl, rfl, rfl⟩
    | keep dst => exact ⟨_, rfl, rfl, rfl, rfl⟩
    | keepMany dsts => exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨sn, hsn, hsf, hss, hsp⟩ := enterS
  obtain ⟨tn, htn, htf, hts, htp⟩ := enterT
  refine ⟨(s.charge runtime 1).1, (t.charge runtime 1).1, sn, tn, ?_, ?_, ?_, ?_⟩
  · simp [hsn, TracedStep.prepend]
  · simp [htn, TracedStep.prepend]
  · exact (charge_erase_eq runtime s.process.reds 1).trans (charge_erase_eq runtime t.process.reds 1).symm
  · refine ⟨hsf.symm ▸ htf.symm ▸ entry, hss.symm ▸ hts.symm ▸ saved,
      hsp.trans (related.process.trans htp.symm)⟩

private theorem writeMany_eq_bindResults (regs : RegFile) (dsts : List Nat) (vals : List FullVal) :
    regs.writeMany dsts vals = bindResults regs dsts vals := by
  induction dsts generalizing regs vals with
  | nil => cases vals <;> rfl
  | cons d rest ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simpa only [RegFile.writeMany, bindResults, List.length_cons, Nat.add_right_cancel_iff,
        List.zip_cons_cons, List.foldl_cons] using ih (regs.write d v) vs

private theorem readArguments_agree {mapping : Nat → Option Nat} {srcRegs dstRegs : RegFile}
    {srcArgs dstArgs : List (Nat × Operand)} {targetVals : List (Nat × FullVal)}
    {dstMap : Nat → Option Nat}
    (paired : List.Forall₂ (fun a b => dstMap a.1 = some b.1 ∧
      ProgramSimulation.OperandAgreement mapping a.2 b.2) srcArgs dstArgs)
    (regs : ProgramSimulation.Registers mapping srcRegs dstRegs)
    (read : InstDceFull.readArguments dstRegs dstArgs = some targetVals) :
    ∃ srcVals, InstDceFull.readArguments srcRegs srcArgs = some srcVals ∧
      List.Forall₂ (fun a b => dstMap a.1 = some b.1 ∧ a.2 = b.2) srcVals targetVals := by
  induction paired generalizing targetVals with
  | nil =>
    cases targetVals with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp [InstDceFull.readArguments] at read
  | @cons a b xs ys head _ ih =>
    simp only [InstDceFull.readArguments, List.mapM_cons] at read ⊢
    cases hRead : b.2.read dstRegs with
    | none => simp [hRead] at read
    | some val =>
      simp only [hRead] at read
      cases hRest : ys.mapM (fun pair => pair.2.read dstRegs |>.map (pair.1, ·)) with
      | none => simp [hRest] at read
      | some restVals =>
        simp only [hRest, Option.map_some] at read
        cases read
        have srcRead : a.2.read srcRegs = some val := (head.2.read regs).trans hRead
        obtain ⟨srcRest, hSrcRest, hRelRest⟩ := ih hRest
        refine ⟨(a.1, val) :: srcRest, ?_, .cons ⟨head.1, rfl⟩ hRelRest⟩
        unfold InstDceFull.readArguments at hSrcRest
        simp only [srcRead, hSrcRest, Option.map_some, Option.pure_def]
        rfl

private theorem writeArguments_agree {mapping : Nat → Option Nat} {srcRegs dstRegs : RegFile}
    {srcVals dstVals : List (Nat × FullVal)}
    (paired : List.Forall₂ (fun a b => mapping a.1 = some b.1 ∧ a.2 = b.2) srcVals dstVals)
    (regs : ProgramSimulation.Registers mapping srcRegs dstRegs)
    (inj : ∀ l r m, mapping l = some m → mapping r = some m → l = r) :
    ProgramSimulation.Registers mapping
      (InstDceFull.writeArguments srcRegs srcVals) (InstDceFull.writeArguments dstRegs dstVals) := by
  induction paired generalizing srcRegs dstRegs with
  | nil => exact regs
  | @cons a b xs ys head _ ih =>
    simp only [InstDceFull.writeArguments, List.foldl_cons]
    exact ih (head.2 ▸ regs.write inj head.1 a.2)

private theorem target_stack_handlers_empty {layout : ProgramSimulation.Relocation}
    {sStk tStk : List Continuation}
    (hStk : List.Forall₂ (ProgramSimulation.ContinuationAgreement layout) sStk tStk) :
    ∀ c ∈ tStk, c.frame.handlers = [] := by
  induction hStk with
  | nil => intro c hc; cases hc
  | cons head _ ih =>
    intro c hc
    cases hc with
    | head => exact head.frame.targetHandlers
    | tail _ hMem => exact ih c hMem

private theorem target_stack_plain {layout : ProgramSimulation.Relocation}
    {sStk tStk : List Continuation}
    (hStk : List.Forall₂ (ProgramSimulation.ContinuationAgreement layout) sStk tStk) :
    ∀ c ∈ tStk, c.callHandler = none := by
  induction hStk with
  | nil => intro c hc; cases hc
  | cons head _ ih =>
    intro c hc
    cases hc with
    | head => exact head.plain.2
    | tail _ hMem => exact ih c hMem

private theorem unwind_done_of_empty {World : Type} (p : Process World) (exc : Exception)
    (f : Frame) (stk : List Continuation) (hf : f.handlers = [])
    (hstk : ∀ c ∈ stk, c.frame.handlers = []) (hplain : ∀ c ∈ stk, c.callHandler = none) :
    FullMachine.unwind p exc f stk = .done [.evExit exc] (.exited exc) := by
  induction stk generalizing f with
  | nil =>
    unfold FullMachine.unwind
    simp [hf]
  | cons c cs ih =>
    have hc : c.frame.handlers = [] := hstk c (.head cs)
    have hcs : ∀ x ∈ cs, x.frame.handlers = [] := fun x hx => hstk x (.tail c hx)
    have hpc : c.callHandler = none := hplain c (.head cs)
    have hpcs : ∀ x ∈ cs, x.callHandler = none := fun x hx => hplain x (.tail c hx)
    unfold FullMachine.unwind
    simp [hf, hpc, ih c.frame hc hcs hpcs]

/-- Every continuing `.next` target step covered by `ProgramSimulation.Site`
matches **exactly one** continuing `.next` step in the source program. -/
theorem programSite_one_step {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {layout : ProgramSimulation.Relocation}
    {s t : State World} (site : ProgramSimulation.Site runtime source target layout s t)
    (related : ProgramSimulation.StateAgreement layout s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ trace s',
      FullSsa.step runtime source s = .next trace s' ∧
      ProgramSimulation.StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output := by
  cases site with
  | missing absent =>
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _ at targetStep
    simp [absent] at targetStep
  | @returns before after sourceCode targetCode operands =>
    have reads := ProgramSimulation.read_operands operands related.frame.regs
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _ at targetStep
    rw [targetCode] at targetStep
    simp only [FullSsa.exec, FullSsa.execTerm] at targetStep
    cases evaluated : after.mapM (Operand.read t.frame.regs) with
    | none => simp [evaluated] at targetStep
    | some values =>
      simp only [evaluated] at targetStep
      have hStackAgree := related.stack
      cases hTStk : t.stack with
      | nil =>
        cases values with
        | nil => simp [returnValues, hTStk] at targetStep
        | cons v vs => cases vs <;> simp [returnValues, hTStk] at targetStep
      | cons tc tRest =>
        rw [hTStk] at hStackAgree
        cases hSStk : s.stack with
        | nil => rw [hSStk] at hStackAgree; cases hStackAgree
        | cons sc sRest =>
          rw [hSStk] at hStackAgree
          cases hStackAgree with
          | cons contAgree restAgree =>
            simp only [returnValues, hTStk] at targetStep
            cases hWrite : tc.frame.regs.writeMany (tc.workerDsts.getD [tc.dst]) values with
            | none => simp [hWrite] at targetStep
            | some tRegs =>
              simp only [hWrite, TracedStep.next.injEq] at targetStep
              obtain ⟨rfl, rfl⟩ := targetStep
              obtain ⟨sRegs, hSWrite, hRegs⟩ :=
                contAgree.frame.regs.writeMany (layout.injective _ _) contAgree.destinations hWrite
              refine ⟨[], ⟨{ sc.frame with regs := sRegs }, sRest, s.process⟩, ?_,
                ⟨⟨contAgree.frame.location, hRegs, contAgree.frame.sourceHandlers,
                  contAgree.frame.targetHandlers, contAgree.frame.sourceCaught,
                  contAgree.frame.targetCaught⟩, restAgree, related.process⟩, rfl⟩
              change (match CoreToFullSsa.codeAt source s with
                | none => TracedStep.stuck
                | some block => FullSsa.exec runtime source s block) = _
              simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, reads, evaluated,
                returnValues, hSStk, hSWrite]
  | @reductions sourceCost targetCost sourceCode targetCode advance regs =>
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _ at targetStep
    rw [targetCode] at targetStep
    simp only [FullSsa.exec, FullSsa.execTerm, State.charge, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨(Spec.charge runtime.sliceReds s.process.reds sourceCost).1,
      ({ s with process := { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds sourceCost).2 } }).advance,
      ?_, ⟨⟨advance, regs, related.frame.sourceHandlers, related.frame.targetHandlers,
        related.frame.sourceCaught, related.frame.targetCaught⟩, related.stack, related.process⟩,
      (charge_erase_eq runtime s.process.reds sourceCost).trans (charge_erase_eq runtime t.process.reds targetCost).symm⟩
    change (match CoreToFullSsa.codeAt source s with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime source s block) = _
    simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, State.charge]
  | @localCall sp tp reps before after sm tm sourceCode targetCode operands entry saved =>
    have reads := ProgramSimulation.read_operands operands related.frame.regs
    change (match CoreToFullSsa.codeAt target t with
      | none => TracedStep.stuck
      | some block => FullSsa.exec runtime target t block) = _ at targetStep
    rw [targetCode] at targetStep
    cases reps with
    | none =>
      simp only [ProgramSimulation.localCallTerm, FullSsa.exec, FullSsa.execTerm] at targetStep
      cases evaluated : after.mapM (Operand.read t.frame.regs) with
      | none => simp [evaluated] at targetStep
      | some args =>
        simp only [evaluated] at targetStep
        obtain ⟨st, tt, sn, tn, hS, hT, hObs, hRel⟩ :=
          enterCall_one_step runtime related (entry args) saved
        have hTargetEq : callLocal runtime t tp args tm = .next tt tn := hT
        rw [hTargetEq, TracedStep.next.injEq] at targetStep
        obtain ⟨rfl, rfl⟩ := targetStep
        refine ⟨st, sn, ?_, hRel, hObs⟩
        change (match CoreToFullSsa.codeAt source s with
          | none => TracedStep.stuck
          | some block => FullSsa.exec runtime source s block) = _
        have hSourceEq : callLocal runtime s sp args sm = .next st sn := hS
        simp only [sourceCode, ProgramSimulation.localCallTerm, FullSsa.exec, FullSsa.execTerm,
          reads, evaluated, hSourceEq]
    | some params =>
      simp only [ProgramSimulation.localCallTerm, FullSsa.exec, FullSsa.execTerm] at targetStep
      cases evaluated : after.mapM (Operand.read t.frame.regs) with
      | none => simp [evaluated] at targetStep
      | some args =>
        simp only [evaluated] at targetStep
        by_cases accepted : CallRep.acceptsAll params args = true
        · simp only [accepted, ↓reduceIte] at targetStep
          obtain ⟨st, tt, sn, tn, hS, hT, hObs, hRel⟩ :=
            enterCall_one_step runtime related (entry args) saved
          have hTargetEq : callLocal runtime t tp args tm = .next tt tn := hT
          rw [hTargetEq, TracedStep.next.injEq] at targetStep
          obtain ⟨rfl, rfl⟩ := targetStep
          refine ⟨st, sn, ?_, hRel, hObs⟩
          change (match CoreToFullSsa.codeAt source s with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime source s block) = _
          have hSourceEq : callLocal runtime s sp args sm = .next st sn := hS
          simp only [sourceCode, ProgramSimulation.localCallTerm, FullSsa.exec, FullSsa.execTerm,
            reads, evaluated, accepted, ↓reduceIte, hSourceEq]
        · simp [accepted] at targetStep
  | @closureCall sf tf sa ta sm tm modAtom index arity args captures sourceEntry targetEntry
      sourceCode targetCode funCorresponds operands funRead argRead correctArity
      sourceFun targetFun ss ts entry saved =>
    have srcFun := (funCorresponds.read related.frame.regs).trans funRead
    have srcArgs := (ProgramSimulation.read_operands operands related.frame.regs).trans argRead
    let ev : Trace := [.evFunCall (.local modAtom index arity) args]
    obtain ⟨st, tt, sn, tn, hS, hT, hObs, hRel⟩ := enterCall_one_step runtime related entry saved
    have hRight : FullSsa.step runtime target t =
        TracedStep.prepend (t.charge runtime 1).1
          (TracedStep.prepend ev (enterCall (t.charge runtime 1).2 ⟨modAtom, targetEntry.pc⟩
            (args ++ captures) tm)) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp [targetCode, FullSsa.exec, FullSsa.execTerm, funRead, argRead, callFun, correctArity,
        targetFun, ts, ev]
    have hLeft : FullSsa.step runtime source s =
        TracedStep.prepend (s.charge runtime 1).1
          (TracedStep.prepend ev (enterCall (s.charge runtime 1).2 ⟨modAtom, sourceEntry.pc⟩
            (args ++ captures) sm)) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp [sourceCode, FullSsa.exec, FullSsa.execTerm, srcFun, srcArgs, callFun, correctArity,
        sourceFun, ss, ev]
    cases hEnterS : enterCall (s.charge runtime 1).2 ⟨modAtom, sourceEntry.pc⟩ (args ++ captures) sm with
    | stuck => simp [hEnterS, TracedStep.prepend] at hS
    | done _ _ => simp [hEnterS, TracedStep.prepend] at hS
    | blocked _ _ => simp [hEnterS, TracedStep.prepend] at hS
    | next eS sn' =>
      cases hEnterT : enterCall (t.charge runtime 1).2 ⟨modAtom, targetEntry.pc⟩ (args ++ captures) tm with
      | stuck => simp [hEnterT, TracedStep.prepend] at hT
      | done _ _ => simp [hEnterT, TracedStep.prepend] at hT
      | blocked _ _ => simp [hEnterT, TracedStep.prepend] at hT
      | next eT tn' =>
        simp only [hEnterS, TracedStep.prepend, TracedStep.next.injEq] at hS
        simp only [hEnterT, TracedStep.prepend, TracedStep.next.injEq] at hT
        obtain ⟨rfl, rfl⟩ := hS
        obtain ⟨rfl, rfl⟩ := hT
        simp only [hEnterT, TracedStep.prepend] at hRight
        rw [hRight, TracedStep.next.injEq] at targetStep
        obtain ⟨rfl, rfl⟩ := targetStep
        refine ⟨(s.charge runtime 1).1 ++ (ev ++ eS), sn', ?_, hRel, ?_⟩
        · simp only [hLeft, hEnterS, TracedStep.prepend]
        · simp only [eraseInternalEvents_append, State.charge, charge_erase_eq, List.nil_append] at hObs ⊢
          rw [hObs]
  | @importCall m n sp tp sa ta sm tm args sourceCode targetCode operands argRead notApply
      sourceExport targetExport entry saved =>
    have srcArgs := (ProgramSimulation.read_operands operands related.frame.regs).trans argRead
    obtain ⟨st, tt, sn, tn, hS, hT, hObs, hRel⟩ := enterCall_one_step runtime related entry saved
    have hLeft : FullSsa.step runtime source s =
        TracedStep.prepend (s.charge runtime 1).1
          (enterCall (s.charge runtime 1).2 ⟨m, sp⟩ args sm) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      cases sm <;> simp [sourceCode, FullSsa.exec, FullSsa.execTerm, srcArgs, callExt,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, sourceExport, enterCall, State.charge, TracedStep.prepend]
    have hRight : FullSsa.step runtime target t =
        TracedStep.prepend (t.charge runtime 1).1
          (enterCall (t.charge runtime 1).2 ⟨m, tp⟩ args tm) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      cases tm <;> simp [targetCode, FullSsa.exec, FullSsa.execTerm, argRead, callExt,
        invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, targetExport, enterCall, State.charge, TracedStep.prepend]
    rw [hRight, hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨st, sn, hLeft.trans hS, hRel, hObs⟩
  | @builtin m n sd td sa ta args sourceCode targetCode operands argRead notApply sourceExport targetExport
      caller advanced preserved destinations =>
    have srcArgs := (ProgramSimulation.read_operands operands related.frame.regs).trans argRead
    have same : { s.process with reds := 0 } = { t.process with reds := 0 } := related.process
    have calls := Runtime.bifCall_reds (runtime := runtime) same
    have hCall : s.frame.point.modAtom = t.frame.point.modAtom := by
      simpa only [State.currentModule] using caller
    cases hInv : runtime.bifCall t.process t.frame.point.modAtom m n args with
    | mk outcome rest =>
      obtain ⟨world', bt⟩ := rest
      let sProc : Process World := { (s.charge runtime 1).2.process with world := world' }
      let tProc : Process World := { (t.charge runtime 1).2.process with world := world' }
      let sCharged : State World := { s with process := sProc }
      let tCharged : State World := { t with process := tProc }
      cases outcome with
      | returned value =>
        have hLeft : FullSsa.step runtime source s =
            .next ((s.charge runtime 1).1 ++ bt)
              (sCharged.advance.withRegs (s.frame.regs.write sd value)) := by
          change (match CoreToFullSsa.codeAt source s with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime source s block) = _
          simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, srcArgs, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved,
            sourceExport, State.charge, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule, calls, hCall, hInv,
            TracedStep.prepend, sCharged, sProc]
          simp [returnCall, TracedStep.prepend]
        have hRight : FullSsa.step runtime target t =
            .next ((t.charge runtime 1).1 ++ bt)
              (tCharged.advance.withRegs (t.frame.regs.write td value)) := by
          change (match CoreToFullSsa.codeAt target t with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime target t block) = _
          simp only [targetCode, FullSsa.exec, FullSsa.execTerm, argRead, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved,
            targetExport, State.charge, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule, hInv,
            TracedStep.prepend, tCharged, tProc]
          simp [returnCall, TracedStep.prepend]
        rw [hRight, TracedStep.next.injEq] at targetStep
        obtain ⟨rfl, rfl⟩ := targetStep
        refine ⟨(s.charge runtime 1).1 ++ bt, _, hLeft,
          ⟨⟨advanced, preserved.write (layout.injective _ _) destinations value,
            related.frame.sourceHandlers, related.frame.targetHandlers,
            related.frame.sourceCaught, related.frame.targetCaught⟩,
            related.stack, ?_⟩, ?_⟩
        · exact congrArg (fun p : Process World => { p with world := world' }) same
        · simp only [eraseInternalEvents_append, State.charge, charge_erase_eq, List.nil_append]
      | raised exc =>
        have hUnw := unwind_done_of_empty tProc exc t.frame t.stack
          related.frame.targetHandlers (target_stack_handlers_empty related.stack)
          (target_stack_plain related.stack)
        dsimp only [tProc, State.charge] at hUnw
        have hRight : FullSsa.step runtime target t =
            .done ((t.charge runtime 1).1 ++ (bt ++ [.evExit exc])) (.exited exc) := by
          change (match CoreToFullSsa.codeAt target t with
            | none => TracedStep.stuck
            | some block => FullSsa.exec runtime target t block) = _
          simp only [targetCode, FullSsa.exec, FullSsa.execTerm, argRead, callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved,
            targetExport, State.charge, Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.currentModule, hInv,
            State.raise, hUnw, TracedStep.prepend, List.append_assoc, List.nil_append]
        rw [hRight] at targetStep
        cases targetStep
  | @primitive before after args results first last sp tp written
      sourceCode targetCode operands read sourceEval targetEval events effects
      advanced preserved defs writeTarget =>
    have srcRead := (ProgramSimulation.read_operands operands related.frame.regs).trans read
    obtain ⟨sRegs, hSWrite, hRegs⟩ :=
      preserved.writeMany (layout.injective _ _) defs writeTarget
    have hLeft : FullSsa.step runtime source s =
        .next first ({ s with process := sp }.advance.withRegs sRegs) := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [sourceCode, FullSsa.exec, execPrim, srcRead, sourceEval,
        ← writeMany_eq_bindResults, hSWrite]
    have hRight : FullSsa.step runtime target t =
        .next last ({ t with process := tp }.advance.withRegs written) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [targetCode, FullSsa.exec, execPrim, read, targetEval,
        ← writeMany_eq_bindResults, writeTarget]
    rw [hRight, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨first, _, hLeft,
      ⟨⟨advanced, hRegs, related.frame.sourceHandlers, related.frame.targetHandlers,
        related.frame.sourceCaught, related.frame.targetCaught⟩, related.stack, effects⟩,
      events⟩
  | @raisePrimitive before after args first last exc sp tp
      _ targetCode _ read _ targetEval _ noTargetEdge _ =>
    have hUnw := unwind_done_of_empty tp exc t.frame t.stack
      related.frame.targetHandlers (target_stack_handlers_empty related.stack)
          (target_stack_plain related.stack)
    have hRight : FullSsa.step runtime target t = .done (last ++ [.evExit exc]) (.exited exc) := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [targetCode, FullSsa.exec, execPrim, read, targetEval, noTargetEdge,
        State.raise, hUnw, TracedStep.prepend]
    rw [hRight] at targetStep
    cases targetStep
  | @guard before after args first last exc sp tp sourcePc targetPc
      sourceCode targetCode operands read sourceEval targetEval sourceEdge targetEdge
      events effects landed regs =>
    have srcRead := (ProgramSimulation.read_operands operands related.frame.regs).trans read
    obtain ⟨st, sn, sJump, sObs, sFrame, sStack, sProc⟩ := jump_one_step runtime { s with process := sp } sourcePc
    obtain ⟨tt, tn, tJump, tObs, tFrame, tStack, tProc⟩ := jump_one_step runtime { t with process := tp } targetPc
    have hLeft : FullSsa.step runtime source s = .next (first ++ st) sn := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [sourceCode, FullSsa.exec, execPrim, srcRead, sourceEval, sourceEdge,
        sJump, TracedStep.prepend]
    have hRight : FullSsa.step runtime target t = .next (last ++ tt) tn := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [targetCode, FullSsa.exec, execPrim, read, targetEval, targetEdge,
        tJump, TracedStep.prepend]
    rw [hRight, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨first ++ st, sn, hLeft, ⟨?_, ?_, sProc.trans (effects.trans tProc.symm)⟩, ?_⟩
    · rw [sFrame, tFrame]
      exact ⟨landed, regs, related.frame.sourceHandlers, related.frame.targetHandlers,
        related.frame.sourceCaught, related.frame.targetCaught⟩
    · simpa only [sStack, tStack] using related.stack
    · simp only [eraseInternalEvents_append, sObs, tObs, events]
  | @conditional sourceCond targetCond sy sn ty tn choose targetArgs
      sourceCode targetCode test selected edge =>
    obtain ⟨read, paired, landed, preserved⟩ := edge
    let left := if choose then sy else sn
    let right := if choose then ty else tn
    have srcSel := (test.read related.frame.regs).trans selected
    obtain ⟨xs, leftRead, vals⟩ := readArguments_agree paired related.frame.regs read
    have regs := writeArguments_agree vals preserved (layout.injective _ _)
    obtain ⟨st, sNext, leftJump, leftObs, leftFrame, leftStack, leftProc⟩ :=
      jump_one_step runtime (s.withRegs (InstDceFull.writeArguments s.frame.regs xs)) left.target
    obtain ⟨tt, tNext, rightJump, rightObs, rightFrame, rightStack, rightProc⟩ :=
      jump_one_step runtime (t.withRegs (InstDceFull.writeArguments t.frame.regs targetArgs)) right.target
    have hLeft : FullSsa.step runtime source s = .next st sNext := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [sourceCode, FullSsa.exec, FullSsa.execTerm, srcSel]
      change (match InstDceFull.readArguments s.frame.regs left.arguments with
        | none => TracedStep.stuck
        | some v => jump runtime (s.withRegs (InstDceFull.writeArguments s.frame.regs v)) left.target) = _
      rw [leftRead]
      exact leftJump
    have hRight : FullSsa.step runtime target t = .next tt tNext := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [targetCode, FullSsa.exec, FullSsa.execTerm, selected]
      change (match InstDceFull.readArguments t.frame.regs right.arguments with
        | none => TracedStep.stuck
        | some v => jump runtime (t.withRegs (InstDceFull.writeArguments t.frame.regs v)) right.target) = _
      rw [read]
      exact rightJump
    rw [hRight, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨st, sNext, hLeft, ⟨?_, ?_, leftProc.trans (related.process.trans rightProc.symm)⟩,
      leftObs.trans rightObs.symm⟩
    · rw [leftFrame, rightFrame]
      exact ⟨landed, regs, related.frame.sourceHandlers, related.frame.targetHandlers,
        related.frame.sourceCaught, related.frame.targetCaught⟩
    · simpa only [leftStack, rightStack, State.withRegs] using related.stack

end ProgramSiteLockstep

section AutomaticSiteInfinite

/-- `RemoveUnreachable`'s existing `ProgramSimulation.Site` coverage
automatically proves `InfiniteTraceRefinesAt` with zero extra progress premises. -/
theorem removeUnreachable_infinite {World : Type} (runtime : Runtime World)
    {sourceFn targetFn : ssa.SsaFunction}
    (run : opt.rewrite.remove_unreachable sourceFn = ok targetFn)
    {source target : FullSsa.Program} (relocation : ProgramSimulation.Relocation)
    (s₀ t₀ : State World) (start : ProgramSimulation.StateAgreement relocation s₀ t₀)
    (identity : targetFn = sourceFn → source = target ∧ s₀ = t₀)
    (covered : ∀ (_layout : RemoveUnreachable.Layout sourceFn targetFn) s t,
      ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
        s₀ t₀ s t →
      ProgramSimulation.StateAgreement relocation s t →
      ProgramSimulation.Site runtime source target relocation s t) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ := by
  rcases RemoveUnreachable.production_layout run with same | hLayout
  · obtain ⟨rfl, rfl⟩ := identity same
    exact InfiniteTraceRefines.refl _ _
  · obtain ⟨layout⟩ := hLayout
    refine infinite_refines_of_paired_nonempty start (fun s t reached rel {_ _} step => ?_)
    obtain ⟨trace, s', hSrc, hRel, hObs⟩ :=
      programSite_one_step (covered layout s t reached rel) rel step
    exact ⟨0, trace, s', by simpa only [List.append_nil] using Segment.cons hSrc (.nil s'), hRel, hObs⟩

/-- Every continuing `.next` step covered by `MergeBlocks.Site` matches at least
one continuing source step (`1` for `unchanged`, `≥ 2` for `merged`). -/
theorem mergeBlocksSite_nonempty {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {layout : ProgramSimulation.Relocation}
    {input outputFn : ssa.SsaFunction} {count : U32} {plan : MergeBlocks.Output input outputFn count}
    {s t : State World} (site : MergeBlocks.Site runtime source target layout plan s t)
    (related : ProgramSimulation.StateAgreement layout s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s (n + 1) trace s' ∧
      ProgramSimulation.StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output := by
  induction site with
  | unchanged localSite =>
    obtain ⟨trace, s', hSrc, hRel, hObs⟩ := programSite_one_step localSite related targetStep
    exact ⟨0, trace, s', by simpa only [List.append_nil] using Segment.cons hSrc (.nil s'), hRel, hObs⟩
  | merged edge _ relatedAtEdge ih =>
    obtain ⟨executed, hidden⟩ := edge.edit.original_jump edge.rows runtime source _
      edge.base edge.entry edge.localEntry edge.point edge.arity edge.code edge.read
    obtain ⟨n, trace, s', seg, hRel, hObs⟩ := ih relatedAtEdge targetStep
    refine ⟨n + 1, (edge.transfer runtime).1 ++ trace, s', Segment.cons executed seg, hRel, ?_⟩
    change eraseInternalEvents (edge.transfer runtime).1 = [] at hidden
    rw [eraseInternalEvents_append, hidden, List.nil_append, hObs]

/-- `MergeBlocks`'s existing `MergeBlocks.Site` coverage automatically proves
`InfiniteTraceRefinesAt` with zero extra progress premises. -/
theorem mergeBlocks_infinite {World : Type} (runtime : Runtime World)
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {source target : FullSsa.Program} (layout : ProgramSimulation.Relocation)
    (s₀ t₀ : State World) (start : ProgramSimulation.StateAgreement layout s₀ t₀)
    (cover : ∀ (outputRows : MergeBlocks.Output input output count) s t,
      ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
        s₀ t₀ s t →
      ProgramSimulation.StateAgreement layout s t →
      MergeBlocks.Site runtime source target layout outputRows s t) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ := by
  obtain ⟨outputRows⟩ := MergeBlocks.production_output run
  refine infinite_refines_of_paired_nonempty start (fun s t reached rel {_ _} step =>
    mergeBlocksSite_nonempty (cover outputRows s t reached rel) rel step)

/-- `SinkSimulation.Site` automatically produces `≥ 1` source steps for
`aligned` and `removed`; callers only supply a local `Nat` rank decrease at
`inserted` sites. -/
theorem sinkSite_progress {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {layout : ProgramSimulation.Relocation}
    {before after : ssa.SsaFunction} {moves : U32} {sweep : SinkLayout.Sweep before after moves}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SinkSimulation.Site runtime source target layout sweep s t)
    (related : ProgramSimulation.StateAgreement layout s t)
    (insertedRank : ∀ {sCur : State World} (atDest : SinkSimulation.ProjectedSite sweep after target t)
      (value : FullVal), rank (atDest.advance value) sCur < rank t sCur)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      ProgramSimulation.StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  induction site with
  | aligned localSite =>
    obtain ⟨trace, s', hSrc, hRel, hObs⟩ := programSite_one_step localSite related targetStep
    exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hSrc (.nil s'),
      hRel, hObs, fun h => by omega⟩
  | removed atSource _ readArgs readValue _ agrees ih =>
    have hSrc := atSource.step runtime readArgs readValue
    obtain ⟨n, trace, s', seg, hRel, hObs, _⟩ := ih agrees insertedRank targetStep
    refine ⟨n + 1, [] ++ trace, s', Segment.cons hSrc seg, hRel, ?_, fun h => by omega⟩
    simpa only [List.nil_append] using hObs
  | inserted atDestination _ _ original readArgs stable agrees =>
    have hT := atDestination.step runtime readArgs (original.replay stable)
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], _, .nil _, agrees, rfl, fun _ => insertedRank atDestination _⟩

/-- `InlineRefinement.Site` automatically produces `≥ 1` source steps for
`enter`, `exit`, and `removedEntryCheck`; callers only supply progress on
`retained` sites. -/
theorem inlineSite_progress {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {p q : ssa.SsaProgram}
    {facts facts' : opt.facts.Facts} {key : opt.inline.InlineKey}
    {out : InlineSite.Production p q facts facts' key}
    {related : State World → State World → Prop} {rank : State World → State World → Nat}
    {s t : State World}
    (site : InlineRefinement.Site runtime source target out related s t)
    (retainedProgress : ProgramSimulation.MatchStep (FullSsa.step runtime source)
        related s (FullSsa.step runtime target t) →
      ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        related s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents output ∧
        (n = 0 → rank t' s' < rank t s))
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | enter enterSite =>
    obtain ⟨saved, entered, sourceStep, point, regs, stack, continuation⟩ :=
      enterSite.call.enter runtime enterSite.sourceReads enterSite.notApply
    have tStep := (InlineSimulation.jump_step runtime target t enterSite.targetCode enterSite.targetReads).step_eq
    have notBack := Nat.not_le_of_lt enterSite.targetForward
    have noCharge : Spec.charge runtime.sliceReds t.process.reds 0 = ([], t.process.reds) := by
      simp [Spec.charge]
    simp only [notBack, ↓reduceIte, noCharge] at tStep
    rw [tStep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, (Spec.charge runtime.sliceReds s.process.reds _).1, entered,
      by simpa only [List.append_nil] using Segment.cons sourceStep.step_eq (.nil entered),
      enterSite.next saved entered point regs stack continuation,
      charge_erase_eq runtime s.process.reds _, fun h => by omega⟩
  | exit exitSite =>
    have sStep : FullSsa.step runtime source s =
        .next [] ⟨{ exitSite.saved.frame with regs := exitSite.restored }, exitSite.rest, s.process⟩ := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [exitSite.sourceCode, FullSsa.exec, FullSsa.execTerm, exitSite.sourceRead,
        returnValues, exitSite.stack, exitSite.returnWrites]
    have tStep := (InlineSimulation.jump_step runtime target t exitSite.targetCode exitSite.targetRead).step_eq
    rw [tStep, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, [], _, by simpa only [List.append_nil] using Segment.cons sStep (.nil _),
      exitSite.joined, (charge_erase_eq runtime t.process.reds _).symm, fun h => by omega⟩
  | @removedEntryCheck cost direct code rest =>
    have sStep : FullSsa.step runtime source s =
        .next (s.charge runtime cost).1 (s.charge runtime cost).2.advance := by
      change (match CoreToFullSsa.codeAt source s with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source s block) = _
      simp only [code, FullSsa.exec, FullSsa.execTerm]
    have matched := rest direct
    rw [targetStep] at matched
    obtain ⟨actual, next, steps, obs, rel⟩ := matched
    obtain ⟨n, seg⟩ := steps_to_segment steps
    refine ⟨n + 1, (s.charge runtime cost).1 ++ actual, next, Segment.cons sStep seg, rel, ?_,
      fun h => by omega⟩
    simp only [eraseInternalEvents_append, State.charge, charge_erase_eq, List.nil_append, obs]
  | retained matched => exact retainedProgress matched targetStep

/-- `Specret.Site` automatically produces `≥ 1` source steps at `success`;
callers only supply a local stutter rank decrease at `attempt`/`fallback` and
progress at `retained`. -/
theorem specretSite_progress {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {p q : ssa.SsaProgram} {wi si : Usize}
    {out : Specret.Production p q wi si}
    {related : State World → State World → Prop} {rank : State World → State World → Nat}
    {s t : State World}
    (site : Specret.Site runtime source target out related s t)
    (stutterRank : ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      related s t' → rank t' s < rank t s)
    (retainedProgress : ProgramSimulation.MatchStep (FullSsa.step runtime source)
        related s (FullSsa.step runtime target t) →
      ∀ {output t'}, FullSsa.step runtime target t = .next output t' →
      ∃ n trace s',
        Segment (FullSsa.step runtime source) s n trace s' ∧
        related s' t' ∧
        eraseInternalEvents trace = eraseInternalEvents output ∧
        (n = 0 → rank t' s' < rank t s))
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | attempt step rel =>
    have hT := step.matches (runtime := runtime) (source := source) rel
    rw [targetStep] at hT
    obtain ⟨actual, next, steps, obs, rel'⟩ := hT
    obtain ⟨n, seg⟩ := steps_to_segment steps
    cases n with
    | zero =>
      cases seg
      exact ⟨0, [], s, .nil s, rel', obs, fun _ => stutterRank targetStep rel'⟩
    | succ m =>
      exact ⟨m + 1, actual, next, seg, rel', obs, fun h => by omega⟩
  | fallback fb =>
    have hT := fb.matches (source := source)
    rw [targetStep] at hT
    obtain ⟨actual, next, steps, obs, rel'⟩ := hT
    obtain ⟨n, seg⟩ := steps_to_segment steps
    cases n with
    | zero =>
      cases seg
      exact ⟨0, [], s, .nil s, rel', obs, fun _ => stutterRank targetStep rel'⟩
    | succ m =>
      exact ⟨m + 1, actual, next, seg, rel', obs, fun h => by omega⟩
  | success succSite =>
    obtain ⟨⟨events, path, hidden⟩, _⟩ := succSite.originalRun.run
    have sourceStep : FullSsa.step runtime source succSite.originalReturn =
        returnValues succSite.originalReturn [.int succSite.raw.toInt] := by
      change (match CoreToFullSsa.codeAt source succSite.originalReturn with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime source succSite.originalReturn block) = _
      simp only [succSite.sourceCode, FullSsa.exec, FullSsa.execTerm, succSite.sourceValue]
    have tStep : FullSsa.step runtime target t = returnValues t [.int succSite.raw.toInt] := by
      change (match CoreToFullSsa.codeAt target t with
        | none => TracedStep.stuck
        | some block => FullSsa.exec runtime target t block) = _
      simp only [succSite.targetCode, FullSsa.exec, FullSsa.execTerm]
      have hRead : [CoreToFullSsa.operand succSite.parameters out.wrapper.boxed].mapM
          (Operand.read t.frame.regs) = some [.int succSite.raw.toInt] := by
        simp [succSite.targetValue]
      rw [hRead]
    cases succSite.frames with
    | root _ targetStack =>
      rw [tStep, returnValues, targetStack] at targetStep
      cases targetStep
    | @caller srcFrame _ srcRest _ srcRegs _ sourceStack targetStack sourceWrites targetWrites next =>
      rw [tStep] at targetStep
      simp only [returnValues, targetStack, targetWrites, TracedStep.next.injEq] at targetStep
      obtain ⟨rfl, rfl⟩ := targetStep
      let reached : State World :=
        ⟨{ srcFrame.frame with regs := srcRegs }, srcRest, succSite.originalReturn.process⟩
      have takes : FullSsa.step runtime source succSite.originalReturn = .next [] reached :=
        sourceStep.trans (by simp only [returnValues, sourceStack, sourceWrites, reached])
      obtain ⟨k, seg⟩ := steps_to_segment path
      refine ⟨k + 1, events ++ [], reached, seg.append (Segment.cons takes (.nil reached)), next,
        ?_, fun h => by omega⟩
      simpa only [List.append_nil, eraseInternalEvents, List.filter_nil] using hidden
  | retained matched => exact retainedProgress matched targetStep

/-- `NativeTco.NativeSite` automatically produces `1` source step at `ordinary`;
callers only supply a local stutter rank decrease at non-advancing TCO
trampoline/charge sites. -/
theorem nativeTcoSite_progress {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {p q : ssa.SsaProgram} {fi : Usize}
    {output : TcoOutput p q fi} {layout : ProgramSimulation.Relocation}
    {rank : State World → State World → Nat} {s t : State World}
    (site : NativeTco.NativeSite runtime source target output layout s t)
    (related : ProgramSimulation.StateAgreement layout s t)
    (stutterRank : ∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
      ProgramSimulation.StateAgreement layout s t' → rank t' s < rank t s)
    {obs : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next obs t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      ProgramSimulation.StateAgreement layout s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | existing tcoSite =>
    cases tcoSite with
    | ordinary localSite =>
      obtain ⟨trace, s', hSrc, hRel, hObs⟩ := programSite_one_step localSite related targetStep
      exact ⟨1, trace, s', by simpa only [List.append_nil] using Segment.cons hSrc (.nil s'),
        hRel, hObs, fun h => by omega⟩
    | entry entrySite =>
      have matched := TcoSimulation.entry_match runtime source related entrySite
      rw [targetStep] at matched
      obtain ⟨actual, next, steps, hObs, hRel⟩ := matched
      obtain ⟨n, seg⟩ := steps_to_segment steps
      cases n with
      | zero =>
        cases seg
        exact ⟨0, [], s, .nil s, hRel, hObs, fun _ => stutterRank targetStep hRel⟩
      | succ m =>
        exact ⟨m + 1, actual, next, seg, hRel, hObs, fun h => by omega⟩
    | tail tailSite =>
      have matched := TcoSimulation.tail_match runtime related tailSite
      rw [targetStep] at matched
      obtain ⟨actual, next, steps, hObs, hRel⟩ := matched
      obtain ⟨n, seg⟩ := steps_to_segment steps
      cases n with
      | zero =>
        cases seg
        exact ⟨0, [], s, .nil s, hRel, hObs, fun _ => stutterRank targetStep hRel⟩
      | succ m =>
        exact ⟨m + 1, actual, next, seg, hRel, hObs, fun h => by omega⟩
  | charge chargeSite =>
    have matched := NativeTco.tail_charge_match runtime source related chargeSite
    rw [targetStep] at matched
    obtain ⟨actual, next, steps, hObs, hRel⟩ := matched
    obtain ⟨n, seg⟩ := steps_to_segment steps
    cases n with
    | zero =>
      cases seg
      exact ⟨0, [], s, .nil s, hRel, hObs, fun _ => stutterRank targetStep hRel⟩
    | succ m =>
      exact ⟨m + 1, actual, next, seg, hRel, hObs, fun h => by omega⟩

/-- `CanonCmps.GuardSite` matches a single guard step in source to a single
guard step in target (strictly 1-to-1 lockstep, zero extra premises). -/
theorem canonCmpsGuardSite_one_step {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {fi b : Usize} {uses : alloc.vec.Vec U32}
    {before after : Specret.Blocks} {facts next : opt.facts.Facts} {n m : U32}
    {edit : CanonCmps.BranchEdit fi b uses before after facts next n m}
    {related : State World → State World → Prop} {s t : State World}
    (site : CanonCmps.GuardSite runtime source target edit related s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ trace s',
      FullSsa.step runtime source s = .next trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output := by
  have sCode : CoreToFullSsa.codeAt source s = some (.prim ⟨LiftCompare.comparisonPrim site.names site.old,
      [CoreToFullSsa.operand site.sourceEntry site.lhs, CoreToFullSsa.operand site.sourceEntry site.rhs],
      [], some site.sourceFail.target⟩) := by
    have h := site.sourceCode
    rw [edit.branch] at h
    simpa [LiftCompare.comparisonGuard, site.one, site.binary, site.originalFailEmpty, site.sourceEdge] using h
  have tCode : CoreToFullSsa.codeAt target t = some (.prim ⟨LiftCompare.comparisonPrim site.names site.new,
      [CoreToFullSsa.operand site.targetEntry site.lhs, CoreToFullSsa.operand site.targetEntry site.rhs],
      [], some site.targetFail.target⟩) := by
    have h := site.targetCode
    simpa [LiftCompare.comparisonGuard, site.one, site.binary, site.swappedFailEmpty, site.targetEdge] using h
  have sStep := CanonCmps.guard_step runtime source s site.names site.old _ _ _ _ _ site.passes
    sCode site.sourceLeft site.sourceRight site.forwardSource site.decision
  have tStep := CanonCmps.guard_step runtime target t site.names site.new _ _ _ _ _ (!site.passes)
    tCode site.targetLeft site.targetRight site.forwardTarget
    (site.complementary.result site.names _ _ _ site.decision)
  rw [tStep, TracedStep.next.injEq] at targetStep
  obtain ⟨rfl, rfl⟩ := targetStep
  exact ⟨[], _, sStep, site.landing, rfl⟩

end AutomaticSiteInfinite

section LockstepPreemption

/-- Automatic preemption certificate preservation for any lockstep/non-empty
local simulation (`1 → ≥ 1` quiet `ssaLocalStep` replay) restricted to
`ProgramReachable` target states. -/
noncomputable def preemption_of_lockstep_local {World : Type} {runtime : Runtime World}
    {source target : FullSsa.Program} {related : State World → State World → Prop}
    (covered : ∀ t, ProgramReachable runtime target t →
      ∃ s, ProgramReachable runtime source s ∧ related t s)
    (sameReds : ∀ {t s}, related t s → s.process.reds = t.process.reds)
    (reductions : ∀ {before trace after},
      ProgramReachable runtime target before →
      ssaLocalStep runtime target before = .next trace after →
      schedulerObs trace = none →
      after.process.reds ≤ before.process.reds)
    (lockstep : ∀ {before trace after sourceBefore},
      ProgramReachable runtime target before →
      ProgramReachable runtime source sourceBefore →
      ssaLocalStep runtime target before = .next trace after →
      schedulerObs trace = none →
      after.process.reds = before.process.reds →
      related before sourceBefore →
      ∃ sourceTrace sourceAfter,
        ssaLocalStep runtime source sourceBefore = .next sourceTrace sourceAfter ∧
        schedulerObs sourceTrace = none ∧
        related after sourceAfter)
    (cert : PreemptionCertificate (reachableLocalStep runtime source)) :
    PreemptionCertificate (reachableLocalStep runtime target) :=
  preemption_of_reachable_nonempty_replay covered sameReds reductions
    (fun cert {_ _ _ _} hReach hSrcReach hLocal quiet noCharge hRel => by
      obtain ⟨sourceTrace, sourceAfter, hSrcLocal, hSrcQuiet, hAfterRel⟩ :=
        lockstep hReach hSrcReach hLocal quiet noCharge hRel
      exact ⟨0, sourceAfter, hAfterRel, .succ ⟨sourceTrace, hSrcLocal, hSrcQuiet⟩ (.zero _)⟩)
    cert

end LockstepPreemption

end BeamcProofs.Opt.FullPassSound
