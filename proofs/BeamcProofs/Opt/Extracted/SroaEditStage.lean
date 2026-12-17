import BeamcProofs.Opt.Extracted.SroaEditTermReads
/-
  One call edit is a program stage.

  Given the wrapper's code in the source (`CallEdit.WrapperFacts`), every
  pair of reached related states progresses (`CallEdit.edit_progress`):
  - outside the caller, and at the caller's retained positions, the two
    programs step in lockstep;
  - a dropped projection is a silent source step in front;
  - the edited call is matched by the source's calls of the wrapper and the
    worker;
  - a return into an edited caller is matched by the wrapper's epilogue.
  Every target step is matched by a non-empty source segment, so the edit
  refines finite and infinite traces (`CallEdit.edit_sound`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess MatchStep Steps)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode callTarget edges)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack)
open SinkLayout (UniqueDefs Defines)

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- The wrapper's code in the source and the edited call in both programs,
as the call edit's stage needs them. -/
structure CallEdit.WrapperFacts (source target : Program) (entry : List ssa.ValId) (wB : Nat) (resW : List Nat) :
    Prop where
  call : ∃ (W : Nat) (reps : List CallRep) (paramOps : List Operand) (w : ssa.SsaFunction),
    (source.blocks edit.module)[wB]? = some (.control (.callWorker W reps paramOps (.keepMany resW))) ∧
    (∀ values : List FullVal, values.length = edit.args.val.length →
      paramOps.mapM (Operand.read (fun reg => values[reg]?)) = some values) ∧
    (w, W) ∈ moduleLayout { p0 with functions := before } edit.module ∧ NoTail w ∧
    (source.blocks edit.module)[posPc edit.caller (edit.base p0) edit.callPos]? =
      some (.control (.callDirect wB (edit.args.val.map (CoreToFullSsa.operand entry))
        (.keepMany [CoreToFullSsa.slot entry tuple]))) ∧
    (target.blocks edit.module)[edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos)]? =
      some (.control (.callWorker (edit.layout p0 edit.module W) reps
        ((edit.args.val.map (CoreToFullSsa.operand entry)).map (rewriteReferenceOperand entry edit.aliases))
        (.keepMany (edit.resultRegs entry))))
  epilogue : ∃ (words : Nat) (resultOps : List Operand) (boxedSlot : Nat) (boxedOp : Operand),
    (source.blocks edit.module)[wB + 1]? = some (.prim ⟨.gcSafepoint words, [], [], none⟩) ∧
    (source.blocks edit.module)[wB + 2]? = some (.prim ⟨.makeTuple, resultOps, [boxedSlot], none⟩) ∧
    (source.blocks edit.module)[wB + 3]? = some (.control (.retMany [boxedOp])) ∧
    (∀ (regs regs' : RegFile) (values : List FullVal), regs.writeMany resW values = some regs' →
      resultOps.mapM (Operand.read regs') = some values) ∧
    (∀ (regs : RegFile) (v : FullVal), boxedOp.read (regs.write boxedSlot v) = some v)
  resultsLength : resW.length = (edit.resultRegs entry).length
  increasing : ∀ (i j : Nat) (hi : i < (edit.resultRegs entry).length) (hj : j < (edit.resultRegs entry).length),
    i < j → (edit.resultRegs entry)[i] < (edit.resultRegs entry)[j]
  callNext : edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos + 1) =
    edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos) + 1

variable {source target : Program}

/-- A primitive without a failure exit continues at the next PC. -/
theorem prim_next_pc {runtime : Runtime World} {program : Program} {s s' : State World} {trace : Trace}
    {body : PrimBlock} (read : (program.blocks s.currentModule)[s.frame.point.pc]? = some (.prim body))
    (noExit : body.failBlock = none) (handlers : s.frame.handlers = [])
    (saved : ∀ c ∈ s.stack, c.frame.handlers = [] ∧ c.callHandler = none) (stepped : step runtime program s = .next trace s') :
    s'.frame.point = ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩ := by
  unfold FullSsa.step at stepped
  rw [read] at stepped
  simp only [exec, execPrim] at stepped
  split at stepped
  · cases stepped
  · split at stepped
    · cases stepped
    · simp only [bindResults] at stepped
      split at stepped
      · cases stepped
        rfl
      · cases stepped
    · simp only [noExit, State.raise, SinkLock.unwind_handlerless _ _ _ _ handlers saved, TracedStep.prepend] at stepped
      cases stepped

/-- **A return into an edited caller progresses.** -/
theorem CallEdit.return_progress (code : ReferenceEditCode (edit.functionEdit p0) source target)
    {wB : Nat} {resW : List Nat}
    (facts : edit.WrapperFacts p0 source target code.original.entry.params.val wB resW)
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
      (edit.EditCont p0 code.original.entry.params.val) (Flagged source) s t)
    (edited : Stack (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
      (edit.EditCont p0 code.original.entry.params.val) (Flagged source) true s.stack t.stack)
    (sameReturn : step runtime target t = .stuck ∨ ∃ values, step runtime source s = returnValues s values ∧
      step runtime target t = returnValues t values) :
    EditProgress (EditPaired (edit.rel p0 source) (edit.view p0 code.original.entry.params.val)
      (edit.WrapCont wB resW) (edit.EditCont p0 code.original.entry.params.val) (Flagged source) runtime source)
      runtime source target s t := by
  rcases sameReturn with stuck | ⟨values, stepS, stepT⟩
  · exact progress_of_segment reached (.inl stuck)
  · obtain ⟨words, resultOps, boxedSlot, boxedOp, gcAt, tupleAt, retAt, readBack, boxedRead⟩ := facts.epilogue
    rcases edit.edited_return p0 code gcAt tupleAt retAt readBack boxedRead facts.resultsLength facts.increasing
        facts.callNext runtime related edited values with
      stuck | ⟨t', trace, s', stepT', ⟨sw, stepW, segment⟩, related', events⟩
    · exact progress_of_segment reached (.inl (stepT.trans stuck))
    · refine progress_of_segment reached (.inr ⟨[], t', [] ++ trace, s', 3, stepT.trans stepT', ?_, related', ?_⟩)
      · exact .cons (stepS.trans stepW) segment
      · simp only [List.nil_append]
        rw [events]
        rfl

section Code

variable {external : Exports}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

/-- **Every pair of the call edit progresses.** -/
theorem CallEdit.edit_progress (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    (typed : TableRespects edit.types edit.substAfter) {wB : Nat} {resW : List Nat}
    (facts : edit.WrapperFacts p0 source target code.original.entry.params.val wB resW)
    (runtime : Runtime World) {s t : State World}
    (paired : EditPaired (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
      (edit.EditCont p0 code.original.entry.params.val) (Flagged source) runtime source s t) :
    EditProgress (EditPaired (edit.rel p0 source) (edit.view p0 code.original.entry.params.val)
      (edit.WrapCont wB resW) (edit.EditCont p0 code.original.entry.params.val) (Flagged source) runtime source)
      runtime source target s t := by
  suffices measured : ∀ n {s t : State World}, edit.callerEnd p0 - s.frame.point.pc = n →
      EditPaired (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
        (edit.EditCont p0 code.original.entry.params.val) (Flagged source) runtime source s t →
      EditProgress (EditPaired (edit.rel p0 source) (edit.view p0 code.original.entry.params.val)
        (edit.WrapCont wB resW) (edit.EditCont p0 code.original.entry.params.val) (Flagged source) runtime source)
        runtime source target s t from measured _ rfl paired
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s t measure paired
  obtain ⟨reached, related⟩ := paired
  let entry := code.original.entry.params.val
  obtain ⟨sameModule, tpc, block, readS⟩ := related.frame.point
  obtain ⟨b, stack, flagB⟩ := related.stack
  -- A frame above an edited caller never tail calls.
  have plainOf (term : Term) (readTerm : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some (.control term))
      (notReturn : ¬ (b = true ∧ ((∃ op, term = .ret op) ∨ (∃ ops, term = .retMany ops)))) :
      (∃ op, term = .ret op) ∨ (∃ ops, term = .retMany ops) ∨ callMode term = some .tail →
      Stack (edit.rel p0 source) (edit.view p0 entry) (edit.WrapCont wB resW) (edit.EditCont p0 entry) (Flagged source)
        false s.stack t.stack := by
    intro shape
    cases b with
    | false => exact stack
    | true =>
      exfalso
      rcases shape with ret | many | tail
      · exact notReturn ⟨rfl, .inl ret⟩
      · exact notReturn ⟨rfl, .inr many⟩
      · exact (flagB rfl).tail_free readTerm tail
  by_cases inside : edit.InCaller p0 s.frame.point
  · obtain ⟨moduleAt, low, high⟩ := id inside
    by_cases atCall : s.frame.point.pc = posPc edit.caller (edit.base p0) edit.callPos
    · obtain ⟨W, reps, paramOps, w, wrapperCall, paramsRead, workerPlaced, workerNoTail, callSrc, callTgt⟩ :=
        facts.call
      have atCall' : s.frame.point = ⟨edit.module, posPc edit.caller (edit.base p0) edit.callPos⟩ := by
        cases sp : s.frame.point with
        | mk m pc =>
          simp only [sp] at moduleAt atCall
          rw [moduleAt, atCall]
      rcases edit.edited_call p0 lowS entries code room ready recorded wrapperCall paramsRead workerPlaced
          workerNoTail callSrc callTgt runtime reached related atCall' with
        stuck | ⟨output, t', trace, s', stepT, segment, related', events⟩
      · exact progress_of_segment reached (.inl stuck)
      · exact progress_of_segment reached (.inr ⟨output, t', trace, s', 1, stepT, segment, related', events⟩)
    · have codeIn : code.original.cfg.contains s.frame.point.pc := by
        change edit.base p0 ≤ s.frame.point.pc ∧ s.frame.point.pc < edit.base p0 + code.original.compiled.size
        have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
        change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
        have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
        change s.frame.point.pc < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length at high
        exact ⟨low, by omega⟩
      obtain ⟨block', readL, located⟩ := code.original.instruction_location codeIn
      have same : block' = block := by
        have readS' := readS
        rw [moduleAt] at readS'
        exact Option.some.inj (readL.symm.trans readS')
      subst same
      cases located with
      | instruction row col blk ins actual rowAt colAt position lowered =>
        have colInside := (List.getElem?_eq_some_iff.mp colAt).1
        have notCall' : (row, col) ≠ edit.callPos := by
          intro same
          apply atCall
          rw [position, ← same]
          rfl
        have source' : (edit.source row blk)[col]? = some ins := by
          unfold CallEdit.source
          split
          · rename_i sameRow
            rw [List.getElem?_set_ne (fun same => notCall' (Prod.ext sameRow same.symm))]
            exact colAt
          · exact colAt
        by_cases keptIns : KeptBy tuple ins = true
        · have kept : (edit.functionEdit p0).keepPc (edit.base p0) edit.module s.frame.point.pc = true := by
            have keepAt := (edit.functionEdit p0).keepPc_instruction (edit.base p0) (block := blk) rowAt
              (Nat.le_of_lt colInside)
            change (edit.functionEdit p0).keepPc (edit.base p0) edit.module
              (blockPc edit.caller (edit.base p0) row + col) = _ at keepAt
            have position' : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + col := position
            rw [position', keepAt]
            simp only [colInside, ↓reduceIte]
            change edit.keep row col = true
            rw [edit.keep_at rowAt]
            simp [source', keptIns]
          refine progress_of_lock reached (edit.caller_lock p0 lowS lowT entries code room ready recorded typed
            runtime reached related inside kept atCall ?_)
          intro term readTerm shape
          rw [readS] at readTerm
          cases readTerm
          obtain ⟨_, notRet, notMany, notTail⟩ := instruction_control lowered
          rcases shape with ⟨op, rfl⟩ | ⟨ops, rfl⟩ | tail
          · exact absurd rfl (notRet op)
          · exact absurd rfl (notMany ops)
          · exact absurd tail notTail
        · obtain ⟨d, i, rfl⟩ : ∃ d i, ins = .TupleGet d tuple i := by
            cases ins with
            | TupleGet d src i =>
              refine ⟨d, i, ?_⟩
              have : src = tuple := by
                have vals : src.val = tuple.val := by simpa [KeptBy] using keptIns
                exact UScalar.eq_of_val_eq vals
              rw [this]
            | _ => simp [KeptBy] at keptIns
          obtain ⟨s', stepS', related'⟩ := edit.drop_step p0 lowS entries code ready recorded runtime reached
            related rowAt colAt moduleAt position
          have readPrim : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.prim ⟨.tupleGet i.val,
              [CoreToFullSsa.operand entry tuple], [CoreToFullSsa.slot entry d], none⟩) := by
            have same := Option.some.inj lowered
            subst same
            exact readS
          have pcNext := prim_next_pc readPrim rfl related.frame.handlers related.saved stepS'
          have shorter : edit.callerEnd p0 - s'.frame.point.pc < n := by
            rw [pcNext]
            show edit.callerEnd p0 - (s.frame.point.pc + 1) < n
            have below : s.frame.point.pc < edit.callerEnd p0 := high
            omega
          exact progress_prepend stepS' (ih _ shorter rfl ⟨.next reached stepS', related'⟩)
      | terminator row blk old rowAt position lowered =>
        by_cases retFlag : b = true ∧ ((∃ op, old = .ret op) ∨ (∃ ops, old = .retMany ops))
        · obtain ⟨bTrue, ret⟩ := retFlag
          subst bTrue
          obtain ⟨targetBlock, reads⟩ := edit.term_reads p0 lowS entries code room ready recorded runtime reached
            related rowAt moduleAt position lowered
          refine edit.return_progress p0 code facts runtime reached related stack ?_
          rcases ret with ⟨op, rfl⟩ | ⟨ops, rfl⟩
          · have stepT : step runtime target t =
                execTerm runtime target t (.ret (rewriteReferenceOperand entry edit.aliases op)) := by
              unfold FullSsa.step
              simp only [State.currentModule, targetBlock]
              rfl
            have stepS : step runtime source s = execTerm runtime source s (.ret op) := by
              unfold FullSsa.step
              simp only [State.currentModule, readS]
              rfl
            cases found : (rewriteReferenceOperand entry edit.aliases op).read t.frame.regs with
            | none => left; rw [stepT]; simp [FullSsa.execTerm, found]
            | some v =>
              right
              refine ⟨[v], ?_, ?_⟩
              · rw [stepS]
                simp [FullSsa.execTerm, reads op (by simp [controlOperands]) v found, returnValue]
              · rw [stepT]
                simp [FullSsa.execTerm, found, returnValue]
          · have stepT : step runtime target t =
                execTerm runtime target t (.retMany (ops.map (rewriteReferenceOperand entry edit.aliases))) := by
              unfold FullSsa.step
              simp only [State.currentModule, targetBlock]
              rfl
            have stepS : step runtime source s = execTerm runtime source s (.retMany ops) := by
              unfold FullSsa.step
              simp only [State.currentModule, readS]
              rfl
            cases found : (ops.map (rewriteReferenceOperand entry edit.aliases)).mapM (Operand.read t.frame.regs) with
            | none => left; rw [stepT]; simp only [FullSsa.execTerm]; rw [found]
            | some vs =>
              right
              refine ⟨vs, ?_, ?_⟩
              · rw [stepS]
                simp only [FullSsa.execTerm]
                rw [ViewLock.reads_map (fun op member v read => reads op (by simpa [controlOperands] using member) v read)
                  found]
              · rw [stepT]
                simp only [FullSsa.execTerm]
                rw [found]
        · have kept : (edit.functionEdit p0).keepPc (edit.base p0) edit.module s.frame.point.pc = true := by
            have keepAt := (edit.functionEdit p0).keepPc_instruction (edit.base p0) (block := blk) rowAt le_rfl
            change (edit.functionEdit p0).keepPc (edit.base p0) edit.module
              (blockPc edit.caller (edit.base p0) row + blk.instrs.val.length) = _ at keepAt
            have position' : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + blk.instrs.val.length :=
              position
            rw [position', keepAt]
            simp
          refine progress_of_lock reached (edit.caller_lock p0 lowS lowT entries code room ready recorded typed
            runtime reached related inside kept atCall ?_)
          intro term readTerm shape
          exact plainOf term readTerm (fun ⟨bTrue, ret⟩ => retFlag ⟨bTrue, by
            rw [readS] at readTerm
            cases readTerm
            exact ret⟩) shape
  · -- Outside the caller.
    by_cases retFlag : b = true ∧ ((∃ op, block = .control (.ret op)) ∨ (∃ ops, block = .control (.retMany ops)))
    · obtain ⟨bTrue, ret⟩ := retFlag
      subst bTrue
      rcases edit.outside_block p0 lowS lowT readS inside with ⟨h, base, codeH, _, _, _, _, _, _, _, readT⟩
      have le : RegLe t.frame.regs s.frame.regs := related.frame.regs.2 inside
      have tAt : (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
          some (rewriteBlock (edit.layout p0 s.frame.point.modAtom) id block) := by
        rw [sameModule, tpc]; exact readT
      refine edit.return_progress p0 code facts runtime reached related stack ?_
      rcases ret with ⟨op, rfl⟩ | ⟨ops, rfl⟩
      · have stepT : step runtime target t = execTerm runtime target t (.ret op) := by
          unfold FullSsa.step
          simp only [State.currentModule, tAt]
          rfl
        have stepS : step runtime source s = execTerm runtime source s (.ret op) := by
          unfold FullSsa.step
          simp only [State.currentModule, readS]
          rfl
        cases found : op.read t.frame.regs with
        | none => left; rw [stepT]; simp [FullSsa.execTerm, found]
        | some v =>
          right
          refine ⟨[v], ?_, ?_⟩
          · rw [stepS]; simp [FullSsa.execTerm, le.read found, returnValue]
          · rw [stepT]; simp [FullSsa.execTerm, found, returnValue]
      · have stepT : step runtime target t = execTerm runtime target t (.retMany ops) := by
          unfold FullSsa.step
          simp only [State.currentModule, tAt]
          show exec runtime target t (.control (.retMany (ops.map id))) = _
          rw [List.map_id]
          rfl
        have stepS : step runtime source s = execTerm runtime source s (.retMany ops) := by
          unfold FullSsa.step
          simp only [State.currentModule, readS]
          rfl
        cases found : ops.mapM (Operand.read t.frame.regs) with
        | none => left; rw [stepT]; simp [FullSsa.execTerm, found]
        | some vs =>
          right
          refine ⟨vs, ?_, ?_⟩
          · rw [stepS]; simp [FullSsa.execTerm, le.reads found]
          · rw [stepT]; simp [FullSsa.execTerm, found]
    · refine progress_of_lock reached (edit.outside_lock p0 lowS lowT entries entry runtime related inside ?_)
      intro term readTerm shape
      exact plainOf term readTerm (fun ⟨bTrue, ret⟩ => retFlag ⟨bTrue, by
        rw [readS] at readTerm
        cases readTerm
        exact ret.imp (fun ⟨op, same⟩ => ⟨op, by rw [same]⟩) (fun ⟨ops, same⟩ => ⟨ops, by rw [same]⟩)⟩) shape

/-- **One call edit is a program stage**, given the wrapper's code in the
source. -/
theorem CallEdit.edit_sound (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    (typed : TableRespects edit.types edit.substAfter) {wB : Nat} {resW : List Nat}
    (facts : edit.WrapperFacts p0 source target code.original.entry.params.val wB resW)
    (runtime : Runtime World) : ProgramPipelineSound runtime source target := by
  let entry := code.original.entry.params.val
  obtain ⟨exportsRel, _, atoms, exportsEq, funsEq⟩ := edit.edit_tables p0 lowS lowT entries entry
  have progress := fun {s t : State World}
      (paired : EditPaired (edit.rel p0 source) (edit.view p0 entry) (edit.WrapCont wB resW) (edit.EditCont p0 entry)
        (Flagged source) runtime source s t) =>
    edit.edit_progress p0 lowS lowT entries code room ready recorded typed facts runtime paired
  have start : ∀ (call : ExportedCall) (process : Process World) {t s : Point}, call.ValidFor source →
      call.entry target = some t → call.entry source = some s →
      EditPaired (edit.rel p0 source) (edit.view p0 entry) (edit.WrapCont wB resW) (edit.EditCont p0 entry)
        (Flagged source) runtime source (State.initial s process call.args) (State.initial t process call.args) := by
    intro call process t s valid targetEntry sourceEntry
    have reached := ProgramReachable.entry (runtime := runtime) call process s valid sourceEntry
    unfold ExportedCall.entry at targetEntry sourceEntry
    split at targetEntry
    · rename_i accepted
      simp only [accepted, ↓reduceIte] at sourceEntry
      split at targetEntry
      · rename_i pc' found
        cases targetEntry
        obtain ⟨pc, sourceFound, rel, entryView⟩ := (exportsRel _ _ _).1 pc' found
        rw [sourceFound] at sourceEntry
        cases sourceEntry
        exact ⟨reached, ⟨rel, rfl, entryView call.args, rfl, rfl⟩, ⟨false, .nil, fun no => by cases no⟩, rfl,
          fun c member => by simp [State.initial] at member, fun c member => by simp [State.initial] at member⟩
      · cases targetEntry
    · cases targetEntry
  refine ⟨fun call => ?_, by rw [funsEq, PcLayout.closure_signatures], atoms, ?_, ?_,
    fun _ _ => ⟨preemption_of_core_lowering lowT runtime⟩⟩
  · unfold ExportedCall.entry
    rw [exportsEq]
    split
    · unfold PcLayout.exports
      cases source.exports call.modAtom call.funAtom call.args.length <;> rfl
    · rfl
  · intro _ call process t s valid targetEntry sourceEntry
    exact ProgramSimulation.observable_trace_refines_paired runtime source target _ _ _
      (start call process valid targetEntry sourceEntry) fun s t _ paired => (progress paired).1
  · intro _ call process t s valid targetEntry sourceEntry
    exact infinite_refines_of_paired_nonempty (start call process valid targetEntry sourceEntry)
      fun s t _ paired output t' stepT => (progress paired).2 stepT

end Code


/-- **Along the production `sroa` pass, every call edit is a program
stage.** Along the actual plan sequence of `opt.sroa.sroa`, for every call
edit of an application's chain whose caller is scope-ready with a recorded
tuple, whose table is typed and whose results have room, and whose source
holds the wrapper's code, the program after the edit refines the program
before it. -/
theorem sroa_edit_stages {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {s s' : ssa.SsaProgram}, PlanStep plans callers i s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          ∀ {b c : Functions} {gi : Usize} {tuple : ssa.ValId}
            (edit : CallEdit b c gi fi s.functions.len arity tuple),
            CallChain fi s.functions.len arity out.installed b → CallChain fi s.functions.len arity c s'.functions →
            ∀ {external : Exports} {source target : Program},
              CoreToFullSsa.program (funIndex := none) { s with functions := b } external = some source →
              CoreToFullSsa.program (funIndex := none) { s with functions := c } ((edit.layout s).exports external) = some target →
              ReferenceExternalEntries { s with functions := b } external →
              ∀ (code : ReferenceEditCode (edit.functionEdit s) source target), Room c → ScopeReady edit.caller →
              Recorded edit.caller tuple arity → TableRespects edit.types edit.substAfter →
              ∀ {wB : Nat} {resW : List Nat}, edit.WrapperFacts s source target code.original.entry.params.val wB resW →
              ∀ runtime : Runtime World, ProgramPipelineSound runtime source target := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro _ _ _ _ edit _ _ _ _ _ lowS lowT entries code room ready recorded typed _ _ wrapperFacts runtime
    exact edit.edit_sound _ lowS lowT entries code room ready recorded typed wrapperFacts runtime

end BeamcProofs.Opt.Extracted.Sroa
