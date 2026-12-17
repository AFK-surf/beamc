import BeamcProofs.Opt.Extracted.SroaEditDrop
import BeamcProofs.Opt.Extracted.SroaInstallStage
/-
  The edited call.

  At the edited call the source calls the wrapper, and the wrapper calls the
  worker; the target calls the worker directly. Both read the same
  arguments, so the worker starts with the same registers in both. Below the
  source's worker frame sit the wrapper's continuation and the caller's;
  below the target's, the caller's, waiting for the results
  (`CallEdit.edited_call`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode callTarget edges)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack Resumes BlockLanding)
open BeamcProofs.Opt.Extracted.SinkLock (charge_erased)
open SinkLayout (UniqueDefs Defines)

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

theorem mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (mapped : xs.mapM f = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped; subst mapped; rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨first, _, others, othersAt, rfl⟩ := mapped
    simp [ih othersAt]

/-- A placed function without tail calls is flagged at its base. -/
theorem flagged_entry {core : ssa.SsaProgram} {external : Exports} {source : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) core external = some source) {w : ssa.SsaFunction} {m W : Nat}
    (placed : (w, W) ∈ moduleLayout core m) (noTail : NoTail w) : Flagged source ⟨m, W⟩ := by
  have wMod := SinkLayout.moduleLayout_member placed
  obtain ⟨code, _, _⟩ := linked_reference_function_at lowered wMod.1 (by rw [wMod.2]; exact placed)
  have size := CoreToFullSsa.function_size_eq_blockPc0 code.lowered
  have nonempty : w.blocks.val ≠ [] := by
    intro empty
    have head := code.entryRead
    rw [empty] at head
    cases head
  have positive := blockPc_end_gt 0 nonempty
  have sizePos : 0 < code.compiled.size := by rw [size]; exact positive
  exact ⟨w, W, code, noTail, wMod.2.symm, le_rfl, Nat.lt_add_of_pos_right sizePos⟩

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

omit lowT in
/-- **At the edited call, the source's call of the wrapper and the
wrapper's call of the worker match the target's call of the worker.** -/
theorem CallEdit.edited_call (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    {wB W : Nat} {reps : List CallRep} {paramOps : List Operand} {resW : List Nat} {w : ssa.SsaFunction}
    (wrapperCall : (source.blocks edit.module)[wB]? =
      some (.control (.callWorker W reps paramOps (.keepMany resW))))
    (paramsRead : ∀ values : List FullVal, values.length = edit.args.val.length →
      paramOps.mapM (Operand.read (fun reg => values[reg]?)) = some values)
    (workerPlaced : (w, W) ∈ moduleLayout { p0 with functions := before } edit.module) (workerNoTail : NoTail w)
    (callSrc : (source.blocks edit.module)[posPc edit.caller (edit.base p0) edit.callPos]? =
      some (.control (.callDirect wB (edit.args.val.map (CoreToFullSsa.operand code.original.entry.params.val))
        (.keepMany [CoreToFullSsa.slot code.original.entry.params.val tuple]))))
    (callTgt : (target.blocks edit.module)[edit.layout p0 edit.module
        (posPc edit.caller (edit.base p0) edit.callPos)]? =
      some (.control (.callWorker (edit.layout p0 edit.module W) reps
        ((edit.args.val.map (CoreToFullSsa.operand code.original.entry.params.val)).map
          (rewriteReferenceOperand code.original.entry.params.val edit.aliases))
        (.keepMany (edit.resultRegs code.original.entry.params.val)))))
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
      (edit.EditCont p0 code.original.entry.params.val) (Flagged source) s t)
    (atCall : s.frame.point = ⟨edit.module, posPc edit.caller (edit.base p0) edit.callPos⟩) :
    step runtime target t = .stuck ∨ ∃ output t' trace s', step runtime target t = .next output t' ∧
      Segment (step runtime source) s 2 trace s' ∧
      Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
        (edit.EditCont p0 code.original.entry.params.val) (Flagged source) s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output := by
  obtain ⟨unique, below, inScope, _, _⟩ := ready
  let entry := code.original.entry.params.val
  obtain ⟨sameModule, tpc, _⟩ := related.frame.point
  have rowInside := (List.getElem?_eq_some_iff.mp edit.oldAt).1
  have colInside := (List.getElem?_eq_some_iff.mp edit.originalAt).1
  have inside : edit.InCaller p0 s.frame.point := by
    rw [atCall]
    exact ⟨rfl, (SinkLayout.position_range edit.caller (edit.base p0) edit.oldAt (Nat.le_of_lt colInside)).1,
      (SinkLayout.position_range edit.caller (edit.base p0) edit.oldAt (Nat.le_of_lt colInside)).2⟩
  have uValid : Valid edit.caller edit.callPos := ⟨rowInside, by
    simp only; rw [(List.getElem?_eq_some_iff.mp edit.oldAt).2]; exact Nat.le_of_lt colInside⟩
  have atPc : s.frame.point.pc = posPc edit.caller (edit.base p0) edit.callPos := by rw [atCall]
  have moduleAt : s.frame.point.modAtom = edit.module := by rw [atCall]
  obtain ⟨initial, args, run⟩ := edit.caller_position p0 lowS entries code reached inside
  obtain ⟨u, uValid', uPc, uReach⟩ := reference_position code.original run
  obtain rfl : u = edit.callPos := pos_pc_inj uValid' uValid (uPc.symm.trans atPc)
  have viewHere : edit.EditRegs p0 entry s.frame.point.pc t.frame.regs s.frame.regs := related.frame.regs.1 inside
  -- The arguments read the same values.
  obtain ⟨us, listed, notTupleUse⟩ := recorded.reads (List.mem_of_getElem? edit.oldAt)
    (List.mem_of_getElem? edit.originalAt) (by
      obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
      rw [shape]; rfl)
  have usesEq := SinkLayout.opt_instr_uses_eq listed
  have argsUses : ∀ a ∈ edit.args.val, a ∈ us.val := by
    intro a member
    rw [usesEq]
    obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
    rw [shape]
    simpa [verifierInstructionUses] using member
  have reads : ∀ op ∈ edit.args.val.map (CoreToFullSsa.operand entry), ∀ v,
      (rewriteReferenceOperand entry edit.aliases op).read t.frame.regs = some v → op.read s.frame.regs = some v := by
    intro op member v found
    obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp member
    have usesMember := argsUses a aIn
    have defined := inScope edit.block.val edit.old edit.oldAt edit.index.val edit.original us edit.originalAt uReach
      listed a usesMember
    obtain ⟨b', p', definesV, _⟩ := id defined
    refine edit.read_id p0 entry room unique below viewHere (defines_below below definesV)
      (fun same => notTupleUse (same ▸ usesMember)) (fun i dropped => ?_) found
    refine ⟨⟨edit.callPos, uValid, atPc.symm, edit.call_dom unique inScope dropped uReach defined⟩, ?_⟩
    obtain ⟨rowD, memberD, get⟩ := dropped
    obtain ⟨rowG, getAt⟩ := List.getElem?_of_mem memberD
    obtain ⟨colG, getInstr⟩ := List.getElem?_of_mem get
    exact (edit.tupleSite getAt getInstr).forwarded_value unique inScope code.original run uValid atPc defined
  -- The target's call.
  have tAt : t.frame.point = ⟨edit.module, edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos)⟩ := by
    cases tp : t.frame.point with
    | mk m pc =>
      simp only [tp] at sameModule tpc
      rw [atCall] at sameModule tpc
      simp only at sameModule tpc
      rw [sameModule, tpc]
  have stepT : step runtime target t = execTerm runtime target t (.callWorker (edit.layout p0 edit.module W) reps
      ((edit.args.val.map (CoreToFullSsa.operand entry)).map (rewriteReferenceOperand entry edit.aliases))
      (.keepMany (edit.resultRegs entry))) := by
    unfold FullSsa.step
    simp only [State.currentModule, tAt, callTgt]
    rfl
  cases readT : ((edit.args.val.map (CoreToFullSsa.operand entry)).map (rewriteReferenceOperand entry edit.aliases)).mapM
      (Operand.read t.frame.regs) with
  | none => left; rw [stepT]; simp only [FullSsa.execTerm]; rw [readT]
  | some values =>
    by_cases accepted : CallRep.acceptsAll reps values = true
    · right
      have readS := ViewLock.reads_map reads readT
      have lengths : values.length = edit.args.val.length := by
        rw [mapM_length readS, List.length_map]
      obtain ⟨b, stack, flag⟩ := related.stack
      let chargedT := (t.charge runtime 1).2
      let t' : State World := ⟨⟨⟨chargedT.currentModule, edit.layout p0 edit.module W⟩, fun reg => values[reg]?, [],
        none⟩, ⟨chargedT.advance.frame, 0, some (edit.resultRegs entry), none⟩ :: chargedT.stack, chargedT.process⟩
      have stepT' : step runtime target t = .next ((t.charge runtime 1).1 ++ []) t' := by
        rw [stepT]
        simp only [FullSsa.execTerm]
        rw [readT]
        simp only [accepted, ↓reduceIte]
        rfl
      let chargedS := (s.charge runtime 1).2
      let s1 : State World := ⟨⟨⟨chargedS.currentModule, wB⟩, fun reg => values[reg]?, [], none⟩,
        ⟨chargedS.advance.frame, 0, some [CoreToFullSsa.slot entry tuple], none⟩ :: chargedS.stack, chargedS.process⟩
      have readCall : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control (.callDirect wB
          (edit.args.val.map (CoreToFullSsa.operand entry)) (.keepMany [CoreToFullSsa.slot entry tuple]))) := by
        change (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = _
        rw [moduleAt, atPc]
        exact callSrc
      have stepS1 : step runtime source s = .next ((s.charge runtime 1).1 ++ []) s1 := by
        unfold FullSsa.step
        rw [readCall]
        simp only [exec, FullSsa.execTerm]
        rw [readS]
        rfl
      let charged1 := (s1.charge runtime 1).2
      let s2 : State World := ⟨⟨⟨charged1.currentModule, W⟩, fun reg => values[reg]?, [], none⟩,
        ⟨charged1.advance.frame, 0, some resW, none⟩ :: charged1.stack, charged1.process⟩
      have s1Module : s1.currentModule = edit.module := by
        change s.frame.point.modAtom = _
        exact moduleAt
      have readWrapper : (source.blocks s1.currentModule)[s1.frame.point.pc]? =
          some (.control (.callWorker W reps paramOps (.keepMany resW))) := by
        rw [s1Module]
        exact wrapperCall
      have stepS2 : step runtime source s1 = .next ((s1.charge runtime 1).1 ++ []) s2 := by
        unfold FullSsa.step
        rw [readWrapper]
        simp only [exec, FullSsa.execTerm]
        rw [paramsRead values lengths]
        simp only [accepted, ↓reduceIte]
        rfl
      have tModule : t.frame.point.modAtom = edit.module := by rw [tAt]
      have codeW := entry_code lowS (point := ⟨edit.module, W⟩) ⟨w, workerPlaced⟩
      refine ⟨_, t', _, s2, stepT', .cons stepS1 (.cons stepS2 (.nil s2)), ?_, ?_⟩
      · refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, rfl, rfl⟩, ⟨true, .edited ?_ ?_ stack ?_, fun _ => ?_⟩, ?_, ?_, ?_⟩
        · change t.frame.point.modAtom = s.frame.point.modAtom
          rw [tModule, moduleAt]
        · change edit.layout p0 edit.module W = edit.layout p0 s.frame.point.modAtom W
          rw [moduleAt]
        · change ∃ b, (source.blocks s.frame.point.modAtom)[W]? = some b
          rw [moduleAt]
          exact codeW
        · change t.frame.point.modAtom = s.frame.point.modAtom
          rw [tModule, moduleAt]
        · change edit.view p0 entry ⟨s.frame.point.modAtom, W⟩ _ _
          rw [moduleAt]
          exact edit.entry_view p0 entry workerPlaced values
        · refine ⟨?_, rfl, rfl⟩
          change (⟨s.frame.point.modAtom, wB + 1⟩ : Point) = _
          rw [moduleAt]
        · refine ⟨?_, rfl, related.frame.handlers, ?_, rfl, related.frame.targetHandlers, ?_⟩
          · change (⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩ : Point) = _
            rw [moduleAt, atPc]
          · change (⟨t.frame.point.modAtom, t.frame.point.pc + 1⟩ : Point) = _
            rw [tAt]
          · have := viewHere
            rw [atPc] at this
            exact this
        · intro isB
          exact (flag isB).stay readCall (call_successor (mode := .keepMany [CoreToFullSsa.slot entry tuple]) rfl
            (by simp))
        · change Flagged source ⟨s.frame.point.modAtom, W⟩
          rw [moduleAt]
          exact flagged_entry lowS workerPlaced workerNoTail
        · exact related.process
        · intro c member
          change c ∈ _ :: _ :: s.stack at member
          rcases List.mem_cons.mp member with rfl | member
          · exact ⟨rfl, rfl⟩
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨related.frame.handlers, rfl⟩
          · exact related.saved c later
        · intro c member
          change c ∈ _ :: t.stack at member
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨related.frame.targetHandlers, rfl⟩
          · exact related.savedTarget c later
      · simp only [List.append_nil]
        rw [eraseInternalEvents_append, charge_erased, charge_erased, charge_erased]
        rfl
    · left
      rw [stepT]
      simp only [FullSsa.execTerm]
      rw [readT]
      simp only [accepted, Bool.false_eq_true, ↓reduceIte]

end Code

end BeamcProofs.Opt.Extracted.Sroa
