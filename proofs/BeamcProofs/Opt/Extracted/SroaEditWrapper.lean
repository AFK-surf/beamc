import BeamcProofs.Opt.Extracted.SroaEditStage
import BeamcProofs.Opt.Extracted.SroaInstallStage
/-
  The wrapper's code in every program along the call edits.

  When function ids are the table indices, a function's id resolves to that
  function at its base (`callee_of_row`). So in any program that holds the
  application's wrapper and a worker with the original's parameters, the
  wrapper lowers to its four PCs: the call to the worker's base, the heap
  check, the tuple construction and the return
  (`AppliedOne.wrapper_code_in`).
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

/-- A function of the table is placed in its module. -/
theorem layout_of_member {core : ssa.SsaProgram} {f : ssa.SsaFunction} (member : f ∈ core.functions.val) :
    ∃ base, (f, base) ∈ moduleLayout core f.mod_atom.val := by
  have memberFilter : f ∈ core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) :=
    List.mem_filter.mpr ⟨member, beq_self_eq_true _⟩
  unfold moduleLayout
  generalize core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) = fs at memberFilter ⊢
  generalize (0 : Nat) = pc0
  induction fs generalizing pc0 with
  | nil => cases memberFilter
  | cons g rest ih =>
    rcases List.mem_cons.mp memberFilter with rfl | later
    · exact ⟨pc0, List.mem_cons_self⟩
    · obtain ⟨b, placed⟩ := ih later _
      exact ⟨b, List.mem_cons_of_mem _ placed⟩

/-- **A function's id resolves to that function at its base.** -/
theorem callee_of_row {core : ssa.SsaProgram} (ids : FunctionIds core) {i : Nat} {f : ssa.SsaFunction}
    (row : core.functions.val[i]? = some f) {id : ssa.FuncId} (idVal : id.val = i) :
    ∃ base, (programLink (funIndex := none) core).callee id = some (f, base) ∧ (f, base) ∈ moduleLayout core f.mod_atom.val := by
  have fId : f.id.val = id.val := by rw [ids i f row, idVal]
  obtain ⟨base0, placed0⟩ := layout_of_member (List.mem_of_getElem? row)
  obtain ⟨base, found⟩ : ∃ base, findEntry (moduleLayout core f.mod_atom.val) id = some base := by
    cases search : findEntry (moduleLayout core f.mod_atom.val) id with
    | some base => exact ⟨base, rfl⟩
    | none =>
      exfalso
      unfold findEntry at search
      have := List.findSome?_eq_none_iff.mp search _ placed0
      simp [fId] at this
  obtain ⟨h, placed, hId⟩ := CoreToFullSsa.findEntry_some_mem found
  have hMember := (SinkLayout.moduleLayout_member placed).1
  obtain ⟨j, hRow⟩ := List.getElem?_of_mem hMember
  have hf : h = f := by
    have jIs : j = i := by rw [← ids j h hRow, hId, idVal]
    rw [jIs, row] at hRow
    exact (Option.some.inj hRow).symm
  rw [hf] at placed
  refine ⟨base, ?_, placed⟩
  change (do
    let candidate ← core.functions.val[id.val]?
    if candidate.id.val ≠ id.val then none else
      let address ← findEntry (moduleLayout core candidate.mod_atom.val) id
      some (candidate, address)) = some (f, base)
  have fId' : f.id.val = i := by rw [fId, idVal]
  rw [idVal, row]
  simp [found, fId']

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- **In any program holding the wrapper and a worker with the original's
parameters, the wrapper lowers to its four PCs.** -/
theorem AppliedOne.wrapper_code_in {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (low : CoreToFullSsa.program (funIndex := none) core external = some program) (ids : FunctionIds core)
    {wB : Nat} (wrapperIn : (out.wrapper, wB) ∈ moduleLayout core out.module)
    {w : ssa.SsaFunction} (workerRow : core.functions.val[out.workerFn.val]? = some w)
    (wConv : w.conv = .UnboxedWorker) (wModule : w.mod_atom.val = out.module)
    (wParams : w.param_types = out.original.param_types) (wResults : w.ret_types.val.length = arity.val)
    (wRegs : RegisterParams w)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32) :
    ∃ W reps, (w, W) ∈ moduleLayout core out.module ∧ (programLink (funIndex := none) core).callee out.workerFn = some (w, W) ∧
      w.param_types.val.mapM (coreHelper% callRep) = some reps ∧
      (program.blocks out.module)[wB]? = some (.control (.callWorker W reps
        (out.params.map (CoreToFullSsa.operand out.params)) (.keepMany out.resultSlots))) ∧
      (program.blocks out.module)[wB + 1]? = some (.prim ⟨.gcSafepoint out.wrapperCode.words.val, [], [], none⟩) ∧
      (program.blocks out.module)[wB + 2]? = some (.prim ⟨.makeTuple,
        out.wrapperCode.results.val.map (CoreToFullSsa.operand out.params),
        [CoreToFullSsa.slot out.params out.wrapperCode.boxedId], none⟩) ∧
      (program.blocks out.module)[wB + 3]? =
        some (.control (.retMany [CoreToFullSsa.operand out.params out.wrapperCode.boxedId])) := by
  obtain ⟨W, callee, placedW⟩ := callee_of_row ids workerRow (id := out.workerFn) rfl
  rw [wModule] at placedW
  obtain ⟨entry, entryAt, count⟩ := out.wrapperCode.paramsCount
  obtain ⟨sameArity, small⟩ := entryArity entry entryAt
  have paramsLength : out.wrapperCode.params.val.length = out.original.param_types.val.length := by
    have small' : out.original.param_types.val.length < 2 ^ 32 := sameArity ▸ small
    rw [count, UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val, sameArity]
    exact Nat.mod_eq_of_lt (by simpa using small')
  obtain ⟨reps, reps_⟩ := wRegs
  have call : CoreToFullSsa.instr out.wrapper wB out.params
      (.CallDirect out.wrapperCode.results (UScalar.cast .U32 p.functions.len) out.wrapperCode.params none)
      (programLink (funIndex := none) core) =
      some (.control (.callWorker W reps (out.params.map (CoreToFullSsa.operand out.params))
        (.keepMany out.resultSlots))) :=
    CoreToFullSsa.instr_worker_call callee (by rw [wModule, out.wrapper_module])
      wConv (by rw [wParams, paramsLength]) (by rw [wResults, out.wrapperCode.resultsCount]) reps_
  have placed : (out.wrapper, wB) ∈ moduleLayout core out.wrapper.mod_atom.val := by
    rw [out.wrapper_module]; exact wrapperIn
  have member : out.wrapper ∈ core.functions.val := (SinkLayout.moduleLayout_member placed).1
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at low member placed
  have entryParams : code.entry.params.val = out.params := by
    have head := code.entryRead
    rw [List.head?_eq_getElem?, out.wrapper_row] at head
    rw [← Option.some.inj head]
  have instrs := out.wrapperCode.instructionsShape
  have at0 : out.wrapperCode.instructions.val[0]? = some (.CallDirect out.wrapperCode.results
      (UScalar.cast .U32 p.functions.len) out.wrapperCode.params none) := by rw [instrs]; rfl
  have at1 : out.wrapperCode.instructions.val[1]? = some (.HeapCheck out.wrapperCode.words) := by rw [instrs]; rfl
  have at2 : out.wrapperCode.instructions.val[2]? = some (.MakeTuple out.wrapperCode.boxedId out.wrapperCode.results
      false) := by rw [instrs]; rfl
  have base0 : blockPc out.wrapper wB 0 = wB := by simp [blockPc]
  obtain ⟨b0, read0, low0⟩ := code.instruction_at out.wrapper_row at0
  obtain ⟨b1, read1, low1⟩ := code.instruction_at out.wrapper_row at1
  obtain ⟨b2, read2, low2⟩ := code.instruction_at out.wrapper_row at2
  obtain ⟨b3, read3, low3⟩ := code.terminator_at out.wrapper_row
  rw [entryParams, link] at low0 low1 low2 low3
  rw [resolve] at low3
  rw [call] at low0
  rw [out.wrapper_module, base0] at read0 read1 read2 read3
  rw [Nat.add_zero] at read0
  refine ⟨W, reps, placedW, callee, reps_, ?_, ?_, ?_, ?_⟩
  · rw [read0, ← Option.some.inj low0]
  · rw [read1]
    have shape : CoreToFullSsa.instr out.wrapper wB out.params (.HeapCheck out.wrapperCode.words)
        (programLink (funIndex := none) core) = some (.prim ⟨.gcSafepoint out.wrapperCode.words.val, [], [], none⟩) := rfl
    rw [shape] at low1
    rw [← Option.some.inj low1]
  · rw [read2]
    have shape : CoreToFullSsa.instr out.wrapper wB out.params
        (.MakeTuple out.wrapperCode.boxedId out.wrapperCode.results false) (programLink (funIndex := none) core) =
        some (.prim ⟨.makeTuple, out.wrapperCode.results.val.map (CoreToFullSsa.operand out.params),
          [CoreToFullSsa.slot out.params out.wrapperCode.boxedId], none⟩) := rfl
    rw [shape] at low2
    rw [← Option.some.inj low2]
  · have length : out.wrapperCode.instructions.val.length = 3 := by rw [instrs]; rfl
    rw [length] at read3
    rw [read3]
    have shape : CoreToFullSsa.term out.wrapper wB out.params (fun _ => none) (.Return out.wrapperCode.ret)
        (programLink (funIndex := none) core) = some (.retMany [CoreToFullSsa.operand out.params out.wrapperCode.boxedId]) := by
      simp [CoreToFullSsa.term, out.wrapperCode.retShape]
    rw [shape] at low3
    rw [← Option.some.inj low3]

end BeamcProofs.Opt.Extracted.Sroa
