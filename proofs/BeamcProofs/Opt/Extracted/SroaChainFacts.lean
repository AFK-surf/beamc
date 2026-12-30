import BeamcProofs.Opt.Extracted.SroaEditWrapper
/-
  The wrapper's facts for every call edit along an application's chain.

  The wrapper's parameters are numbered by position, so it reads back the
  arguments it was called with (`AppliedOne.params_read`). The call's fresh
  results are numbered past the caller's values, so their registers
  increase (`CallEdit.results_increasing`). The call is retained, so the
  layout moves the PC after it next to the moved call
  (`CallEdit.call_next`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

local elab "coreHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

/-- Reading operands numbered by position from registers holding the
values in order. -/
theorem positional_read {xs : List ssa.ValId} (positional : ∀ (j : Nat) (inside : j < xs.length),
    CoreToFullSsa.slot xs xs[j] = j) {values : List FullVal} (lengths : values.length = xs.length) :
    (xs.map (CoreToFullSsa.operand xs)).mapM (Operand.read (fun reg => values[reg]?)) = some values := by
  have general : ∀ k, k ≤ xs.length →
      ((xs.take k).map (CoreToFullSsa.operand xs)).mapM (Operand.read (fun reg => values[reg]?)) =
        some (values.take k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro within
      have prior := ih (by omega)
      have kx : k < xs.length := by omega
      have kv : k < values.length := by omega
      rw [List.take_add_one, List.take_add_one, List.map_append, List.mapM_append, prior]
      rw [List.getElem?_eq_getElem kx, List.getElem?_eq_getElem kv]
      simp [CoreToFullSsa.operand, Operand.read, positional k kx, List.getElem?_eq_getElem kv]
  have all := general xs.length le_rfl
  rwa [List.take_length, ← lengths, List.take_length] at all

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- **The wrapper reads back the arguments it was called with.** -/
theorem AppliedOne.params_read {values : List FullVal} (lengths : values.length = out.params.length) :
    (out.params.map (CoreToFullSsa.operand out.params)).mapM (Operand.read (fun reg => values[reg]?)) = some values :=
  positional_read (fun _ inside => out.param_slot inside) lengths

/-- The wrapper has one parameter per parameter type. -/
theorem AppliedOne.params_length (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32) :
    out.params.length = out.original.param_types.val.length := by
  obtain ⟨entry, entryAt, count⟩ := out.wrapperCode.paramsCount
  obtain ⟨sameArity, small⟩ := entryArity entry entryAt
  have small' : out.original.param_types.val.length < 2 ^ 32 := sameArity ▸ small
  change out.wrapperCode.params.val.length = _
  rw [count, UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val, sameArity]
  exact Nat.mod_eq_of_lt (by simpa using small')

variable {before after : Functions} {gi wid : Usize} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple)

/-- A value outside the entry parameters sits past them. -/
theorem slot_outside {entry : List ssa.ValId} {v : ssa.ValId} (outside : v ∉ entry) :
    CoreToFullSsa.slot entry v = entry.length + v.val := by
  unfold CoreToFullSsa.slot
  rw [List.idxOf?_eq_none_iff.mpr outside]

/-- **The registers of the call's results increase.** -/
theorem CallEdit.results_increasing (room : Room after) (below : DefsBelow edit.caller) {first : ssa.SsaBlock}
    (firstAt : edit.caller.blocks.val[0]? = some first) :
    ∀ (i j : Nat) (hi : i < (edit.resultRegs first.params.val).length)
      (hj : j < (edit.resultRegs first.params.val).length), i < j →
      (edit.resultRegs first.params.val)[i] < (edit.resultRegs first.params.val)[j] := by
  intro i j hi hj lt
  have hi' : i < edit.results.val.length := by simpa [CallEdit.resultRegs] using hi
  have hj' : j < edit.results.val.length := by simpa [CallEdit.resultRegs] using hj
  obtain ⟨_, _, ids⟩ := edit.current_shape
  have fits := edit.caller_room room
  have count := edit.allocations.count
  have value (k : Nat) (inside : k < edit.results.val.length) :
      edit.results.val[k].val = edit.caller.val_types.val.length + k := by
    rw [ids k _ (List.getElem?_eq_getElem inside), Nat.mod_eq_of_lt (by omega)]
  have outside (k : Nat) (inside : k < edit.results.val.length) : edit.results.val[k] ∉ first.params.val := by
    intro member
    have low := below first (List.mem_of_getElem? firstAt) _ (List.mem_append_left _ member)
    rw [value k inside] at low
    omega
  simp only [CallEdit.resultRegs, List.getElem_map]
  rw [slot_outside (outside i hi'), slot_outside (outside j hj'), value i hi', value j hj']
  omega

/-- **The layout moves the PC after the call next to the moved call.** -/
theorem CallEdit.call_next (p0 : ssa.SsaProgram) :
    edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos + 1) =
      edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos) + 1 := by
  have inside := (List.getElem?_eq_some_iff.mp edit.originalAt).1
  have keepAt : edit.keep edit.block.val edit.index.val = true := by
    rw [edit.keep_at edit.oldAt]
    have source : (edit.source edit.block.val edit.old)[edit.index.val]? = some edit.newCall := by
      unfold CallEdit.source
      simp only [↓reduceIte]
      rw [List.getElem?_set_self inside]
    simp [source, KeptBy]
  have first := (edit.functionEdit p0).column_pc (block := edit.old) edit.oldAt (Nat.le_of_lt inside)
  have second := (edit.functionEdit p0).column_pc (block := edit.old) (column := edit.index.val + 1) edit.oldAt inside
  change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) edit.block.val + edit.index.val) = _ at first
  change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) edit.block.val + (edit.index.val + 1)) = _
    at second
  change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) edit.block.val + edit.index.val + 1) =
    edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) edit.block.val + edit.index.val) + 1
  rw [← Nat.add_assoc] at second
  rw [second, first, position_succ]
  change _ + (_ + (if edit.keep edit.block.val edit.index.val = true then 1 else 0)) = _
  simp [keepAt, Nat.add_assoc]

section Code

variable (p0 : ssa.SsaProgram) {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
include lowS

/-- **At the edited call the source calls the wrapper.** -/
theorem CallEdit.call_source (code : ReferenceEditCode (edit.functionEdit p0) source target)
    (ids : FunctionIds { p0 with functions := before }) {wrapper : ssa.SsaFunction}
    (wrapperRow : before.val[fi.val]? = some wrapper) (wrapperBoxed : wrapper.conv = .Boxed)
    (wrapperModule : wrapper.mod_atom.val = edit.module) (wrapperRet : wrapper.ret_types.val.length = 1) :
    ∃ wB, (wrapper, wB) ∈ moduleLayout { p0 with functions := before } edit.module ∧
      (source.blocks edit.module)[posPc edit.caller (edit.base p0) edit.callPos]? =
        some (.control (.callDirect wB (edit.args.val.map (CoreToFullSsa.operand code.original.entry.params.val))
          (.keepMany [CoreToFullSsa.slot code.original.entry.params.val tuple]))) := by
  obtain ⟨noFail, wrapperFn, wrapperAt, arityEq⟩ := edit.replaced_call lowS
  rw [wrapperRow] at wrapperAt
  cases Option.some.inj wrapperAt
  obtain ⟨row, instr, rowAt, instrAt, direct⟩ := edit.location
  rw [edit.oldAt] at rowAt
  cases Option.some.inj rowAt
  rw [edit.originalAt] at instrAt
  cases Option.some.inj instrAt
  obtain ⟨dsts, callee, args, failure, shape, calleeIs, single⟩ := direct_result_sound direct
  obtain ⟨ids', callee', single', shape'⟩ := edit.onlyResult
  rw [shape'] at shape
  cases shape
  have calleeVal : callee.val = fi.val := by
    have := congrArg (fun x : Usize => x.val) calleeIs
    simp only [UScalar.cast_val_eq] at this
    rw [← this]
    scalar_tac
  obtain ⟨wB, resolved, placed⟩ := callee_of_row ids wrapperRow (id := callee) calleeVal
  rw [wrapperModule] at placed
  refine ⟨wB, placed, ?_⟩
  obtain ⟨actual, read, lowered⟩ := code.original.instruction_at edit.oldAt edit.originalAt
  rw [code.originalLink, shape', noFail] at lowered
  have call := CoreToFullSsa.instr_boxed_local_call (f := edit.caller) (base := edit.base p0)
    (entry := code.original.entry.params.val) resolved (by rw [wrapperModule]) wrapperBoxed
    (by rw [arityEq]) (by rw [wrapperRet, single']; rfl)
  change CoreToFullSsa.instr edit.caller (edit.base p0) _ _ _ = _ at lowered
  rw [call] at lowered
  rw [← Option.some.inj lowered] at read
  simp only [single', List.map_cons, List.map_nil] at read
  exact read

/-- **At the edited call the target calls the worker.** -/
theorem CallEdit.call_target (code : ReferenceEditCode (edit.functionEdit p0) source target)
    (typed : TableRespects edit.types edit.substAfter) {w : ssa.SsaFunction} {W : Nat} {reps : List CallRep}
    (workerCallee : (programLink (funIndex := none) { p0 with functions := before }).callee (UScalar.cast .U32 wid) = some (w, W))
    (wConv : w.conv = .UnboxedWorker) (wModule : w.mod_atom.val = edit.module)
    (wArity : w.param_types.val.length = edit.args.val.length)
    (wResults : w.ret_types.val.length = edit.results.val.length)
    (wReps : w.param_types.val.mapM (coreHelper% callRep) = some reps) :
    (target.blocks edit.module)[edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos)]? =
      some (.control (.callWorker (edit.layout p0 edit.module W) reps
        ((edit.args.val.map (CoreToFullSsa.operand code.original.entry.params.val)).map
          (rewriteReferenceOperand code.original.entry.params.val edit.aliases))
        (.keepMany (edit.resultRegs code.original.entry.params.val)))) := by
  obtain ⟨noFail, _⟩ := edit.replaced_call lowS
  have inside := (List.getElem?_eq_some_iff.mp edit.originalAt).1
  have source : (edit.source edit.block.val edit.old)[edit.index.val]? = some edit.newCall := by
    unfold CallEdit.source
    simp only [↓reduceIte]
    rw [List.getElem?_set_self inside]
  have lowered : CoreToFullSsa.instr edit.caller (edit.functionEdit p0).referenceBase code.original.entry.params.val
      edit.newCall code.original.link = some (.control (.callWorker W reps
        (edit.args.val.map (CoreToFullSsa.operand code.original.entry.params.val))
        (.keepMany (edit.results.val.map (CoreToFullSsa.slot code.original.entry.params.val))))) := by
    rw [code.originalLink]
    simp only [CallEdit.newCall, noFail]
    exact CoreToFullSsa.instr_worker_call workerCallee (by rw [wModule]) wConv wArity wResults wReps
  exact edit.code_kept p0 code typed edit.oldAt source (by simp [KeptBy])
    (by simp [referenceTypeReads]) lowered


/-- **The wrapper's facts at an edit along the chain**: the wrapper and
the worker sit in the program before the edit, the worker without tail
calls. -/
theorem CallEdit.wrapper_facts (widIs : wid = p.functions.len)
    (code : ReferenceEditCode (edit.functionEdit p0) source target)
    (typed : TableRespects edit.types edit.substAfter) (ids : FunctionIds { p0 with functions := before })
    (wrapperRow : before.val[fi.val]? = some out.wrapper)
    (worker : WorkerAt before wid out.original.mod_atom out.original.param_types arity)
    (workerNoTail : ∀ w, before.val[(UScalar.cast .U32 wid : U32).val]? = some w → NoTail w)
    (callerModule : edit.caller.mod_atom = out.original.mod_atom) (room : Room after)
    (below : DefsBelow edit.caller) (wrapperRoom : out.wrapper.val_types.val.length ≤ 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32) :
    ∃ wB, edit.WrapperFacts p0 source target code.original.entry.params.val wB out.resultSlots := by
  subst widIs
  obtain ⟨w, wRow, _, wConv, wMod, wResults, wParams, wRegs⟩ := worker
  have sameModule : out.module = edit.module := by
    simp only [AppliedOne.module, CallEdit.module, callerModule]
  have wModule : w.mod_atom.val = out.module := by rw [wMod]
  have wrapperModule : out.wrapper.mod_atom.val = edit.module := by rw [out.wrapper_module, sameModule]
  have wrapperBoxed : out.wrapper.conv = .Boxed := by rw [out.wrapperCode.metadata]; exact out.candidate.boxed
  have wrapperRet : out.wrapper.ret_types.val.length = 1 := by
    rw [out.wrapperCode.metadata]; simp [out.candidate.signature]
  obtain ⟨wB, placedWrapper, callSrc⟩ := edit.call_source p0 lowS code ids wrapperRow wrapperBoxed wrapperModule
    wrapperRet
  have wrapperIn : (out.wrapper, wB) ∈ moduleLayout { p0 with functions := before } out.module := by
    rw [sameModule]; exact placedWrapper
  obtain ⟨W, reps, placedW, callee, reps_, c0, c1, c2, c3⟩ :=
    out.wrapper_code_in lowS ids wrapperIn wRow wConv wModule wParams wResults wRegs entryArity
  obtain ⟨_, wrapperFn, wrapperAt, arityEq⟩ := edit.replaced_call lowS
  rw [wrapperRow] at wrapperAt
  cases Option.some.inj wrapperAt
  have wrapperParams : out.wrapper.param_types = out.original.param_types := by
    rw [out.wrapperCode.metadata]
  have wArity : w.param_types.val.length = edit.args.val.length := by rw [wParams, ← wrapperParams, arityEq]
  have count := edit.allocations.count
  have wResults' : w.ret_types.val.length = edit.results.val.length := by rw [wResults, count]
  have callTgt := edit.call_target p0 lowS code typed callee wConv (by rw [wModule, sameModule]) wArity wResults'
    reps_
  have paramsLength := out.params_length entryArity
  have firstAt : edit.caller.blocks.val[0]? = some code.original.entry := by
    rw [← List.head?_eq_getElem?]; exact code.original.entryRead
  have slotsIncreasing : ∀ (i j : Nat) (hi : i < out.resultSlots.length) (hj : j < out.resultSlots.length), i < j →
      out.resultSlots[i] < out.resultSlots[j] := by
    intro i j hi hj lt
    rw [out.result_slots_at wrapperRoom hi, out.result_slots_at wrapperRoom hj]
    omega
  have argsLength : edit.args.val.length = out.original.param_types.val.length := by rw [← wArity, wParams]
  rw [sameModule] at c0 c1 c2 c3 placedW
  refine ⟨wB, ⟨⟨W, reps, _, w, c0, fun values lengths => out.params_read (by omega), placedW,
    workerNoTail w wRow, callSrc, callTgt⟩, ⟨_, _, _, _, c1, c2, c3, fun regs regs' values written => ?_,
    fun regs v => by simp [CoreToFullSsa.operand, Operand.read, RegFile.write]⟩, ?_,
    edit.results_increasing room below firstAt, edit.call_next p0⟩⟩
  · rw [read_operands]
    have readBack := writeMany_read_back slotsIncreasing written
    simp only [AppliedOne.resultSlots, List.mapM_map] at readBack
    exact readBack
  · simp [AppliedOne.resultSlots, CallEdit.resultRegs, out.wrapperCode.resultsCount, count]

end Code

end BeamcProofs.Opt.Extracted.Sroa
