import BeamcProofs.Opt.Extracted.SroaInstallLock
import BeamcProofs.Opt.FullPassSound.Gvn.EntryLowering
/-
  The installed wrapper's code.

  The worker's id names only the worker once the function ids are the table
  indices, so the linker resolves the wrapper's call to the worker's moved
  base (`AppliedOne.worker_callee`). The wrapper lowers at the original's
  base to four PCs: the call to the worker, the heap check, the tuple
  construction and the return (`AppliedOne.wrapper_code`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink layout_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- The worker's function id. -/
abbrev AppliedOne.workerFn (_out : AppliedOne p q fi arity) : ssa.FuncId := UScalar.cast .U32 p.functions.len

theorem AppliedOne.workerFn_val (fits : p.functions.val.length < 2 ^ 32) :
    out.workerFn.val = p.functions.val.length := by
  rw [UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val]
  exact Nat.mod_eq_of_lt (by simpa using fits)

/-- **The worker's id finds the worker's moved base.** -/
theorem AppliedOne.find_worker (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32) :
    findEntry (moduleLayout out.installedProgram out.module) out.workerFn = some out.workerTarget := by
  refine (out.replacement.linked_entry out.relocates out.module out.workerFn).trans ?_
  change (findEntry (moduleLayout { p with functions := out.beforeCalls } out.module) out.workerFn).map
    (out.layout out.module) = _
  rw [layout_append out.appended, CoreToFullSsa.findEntry_append]
  have workerModule : out.worker.mod_atom.val = out.module := by rw [out.workerHeader]
  have none_ : findEntry (moduleLayout p out.module) out.workerFn = none := by
    apply CoreToFullSsa.findEntry_none_of_forall
    rintro ⟨g, b⟩ member
    obtain ⟨gMember, _⟩ := SinkLayout.moduleLayout_member member
    obtain ⟨i, atI⟩ := List.getElem?_of_mem gMember
    have bound := (List.getElem?_eq_some_iff.mp atI).1
    simp only
    rw [ids i g atI, out.workerFn_val fits]
    omega
  have workerId : out.worker.id.val = out.workerFn.val := by rw [out.worker_id fits, out.workerFn_val fits]
  rw [none_]
  simp only [workerModule, ite_true, Option.none_or]
  simp [findEntry, workerId]

/-- **The wrapper's call resolves to the worker's moved base.** -/
theorem AppliedOne.worker_callee (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32) :
    (programLink (funIndex := none) out.installedProgram).callee out.workerFn = some (out.worker, out.workerTarget) := by
  have row : out.installedProgram.functions.val[out.workerFn.val]? = some out.worker := by
    show out.installed.val[out.workerFn.val]? = _
    rw [out.workerFn_val fits]
    exact out.worker_installed
  have workerId : out.worker.id.val = out.workerFn.val := by rw [out.worker_id fits, out.workerFn_val fits]
  have workerModule : out.worker.mod_atom.val = out.module := by rw [out.workerHeader]
  have found := out.find_worker ids fits
  rw [← workerModule] at found
  change (do
    let f ← out.installedProgram.functions.val[out.workerFn.val]?
    if f.id.val ≠ out.workerFn.val then none else
    let pc ← findEntry (moduleLayout out.installedProgram f.mod_atom.val) out.workerFn
    return (f, pc)) = some (out.worker, out.workerTarget)
  rw [row]
  simp only [Option.bind_eq_bind, Option.bind_some, workerId, ne_eq, not_true_eq_false, ite_false, found]
  rfl

/-- The wrapper's entry parameters. -/
abbrev AppliedOne.params : List ssa.ValId := out.wrapperCode.params.val

/-- The wrapper's call of the worker, lowered. -/
theorem AppliedOne.wrapper_call (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) (base : Nat) :
    ∃ reps, CoreToFullSsa.instr out.wrapper base out.params
      (.CallDirect out.wrapperCode.results (UScalar.cast .U32 p.functions.len) out.wrapperCode.params none)
      (programLink (funIndex := none) out.installedProgram) =
      some (.control (.callWorker out.workerTarget reps (out.params.map (CoreToFullSsa.operand out.params))
        (.keepMany out.resultSlots))) := by
  obtain ⟨entry, entryAt, count⟩ := out.wrapperCode.paramsCount
  obtain ⟨sameArity, small⟩ := entryArity entry entryAt
  have paramsLength : out.wrapperCode.params.val.length = out.original.param_types.val.length := by
    have small' : out.original.param_types.val.length < 2 ^ 32 := sameArity ▸ small
    rw [count, UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val, sameArity]
    exact Nat.mod_eq_of_lt (by simpa using small')
  obtain ⟨reps, reps_⟩ := registers
  refine ⟨reps, ?_⟩
  exact CoreToFullSsa.instr_worker_call (out.worker_callee ids fits)
    (by rw [out.workerHeader, out.wrapperCode.metadata]) (by rw [out.workerHeader]; exact out.workerConv)
    (by rw [out.workerParameters, paramsLength])
    (by rw [out.workerResults, List.length_replicate, out.wrapperCode.resultsCount])
    (by rw [out.workerParameters]; exact reps_)

theorem AppliedOne.wrapper_module : out.wrapper.mod_atom.val = out.module := by
  rw [out.wrapperCode.metadata]

theorem AppliedOne.wrapper_row :
    out.wrapper.blocks.val[0]? = some ⟨0#u32, out.wrapperCode.params, out.wrapperCode.instructions,
      .Return out.wrapperCode.ret⟩ := by
  rw [out.wrapperCode.blockShape]
  rfl

/-- **The installed wrapper's four PCs.** -/
theorem AppliedOne.wrapper_code (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) {external : Exports} {target : Program}
    (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram external = some target) :
    ∃ reps, (target.blocks out.module)[out.base]? = some (.control (.callWorker out.workerTarget reps
        (out.params.map (CoreToFullSsa.operand out.params)) (.keepMany out.resultSlots))) ∧
      (target.blocks out.module)[out.base + 1]? = some (.prim ⟨.gcSafepoint out.wrapperCode.words.val, [], [], none⟩) ∧
      (target.blocks out.module)[out.base + 2]? = some (.prim ⟨.makeTuple,
        out.wrapperCode.results.val.map (CoreToFullSsa.operand out.params),
        [CoreToFullSsa.slot out.params out.wrapperCode.boxedId], none⟩) ∧
      (target.blocks out.module)[out.base + 3]? =
        some (.control (.retMany [CoreToFullSsa.operand out.params out.wrapperCode.boxedId])) := by
  have placed : (out.wrapper, out.base) ∈ moduleLayout out.installedProgram out.wrapper.mod_atom.val :=
    out.replacement.selected_locations.2
  have member : out.wrapper ∈ out.installedProgram.functions.val := (SinkLayout.moduleLayout_member placed).1
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at lowT member placed
  have entry : code.entry.params.val = out.params := by
    have head := code.entryRead
    rw [List.head?_eq_getElem?, out.wrapper_row] at head
    rw [← Option.some.inj head]
  obtain ⟨reps, call⟩ := out.wrapper_call ids fits entryArity registers out.base
  have instrs := out.wrapperCode.instructionsShape
  have at0 : out.wrapperCode.instructions.val[0]? = some (.CallDirect out.wrapperCode.results
      (UScalar.cast .U32 p.functions.len) out.wrapperCode.params none) := by rw [instrs]; rfl
  have at1 : out.wrapperCode.instructions.val[1]? = some (.HeapCheck out.wrapperCode.words) := by rw [instrs]; rfl
  have at2 : out.wrapperCode.instructions.val[2]? = some (.MakeTuple out.wrapperCode.boxedId out.wrapperCode.results
      false) := by rw [instrs]; rfl
  have base0 : blockPc out.wrapper out.base 0 = out.base := by simp [blockPc]
  obtain ⟨b0, read0, low0⟩ := code.instruction_at out.wrapper_row at0
  obtain ⟨b1, read1, low1⟩ := code.instruction_at out.wrapper_row at1
  obtain ⟨b2, read2, low2⟩ := code.instruction_at out.wrapper_row at2
  obtain ⟨b3, read3, low3⟩ := code.terminator_at out.wrapper_row
  rw [entry, link] at low0 low1 low2 low3
  rw [resolve] at low3
  rw [call] at low0
  rw [out.wrapper_module, base0] at read0 read1 read2 read3
  rw [Nat.add_zero] at read0
  refine ⟨reps, ?_, ?_, ?_, ?_⟩
  · rw [read0, ← Option.some.inj low0]
  · rw [read1]
    have shape : CoreToFullSsa.instr out.wrapper out.base out.params (.HeapCheck out.wrapperCode.words)
        (programLink (funIndex := none) out.installedProgram) = some (.prim ⟨.gcSafepoint out.wrapperCode.words.val, [], [], none⟩) := rfl
    rw [shape] at low1
    rw [← Option.some.inj low1]
  · rw [read2]
    have shape : CoreToFullSsa.instr out.wrapper out.base out.params
        (.MakeTuple out.wrapperCode.boxedId out.wrapperCode.results false) (programLink (funIndex := none) out.installedProgram) =
        some (.prim ⟨.makeTuple, out.wrapperCode.results.val.map (CoreToFullSsa.operand out.params),
          [CoreToFullSsa.slot out.params out.wrapperCode.boxedId], none⟩) := rfl
    rw [shape] at low2
    rw [← Option.some.inj low2]
  · have length : out.wrapperCode.instructions.val.length = 3 := by rw [instrs]; rfl
    rw [length] at read3
    rw [read3]
    have shape : CoreToFullSsa.term out.wrapper out.base out.params (fun _ => none) (.Return out.wrapperCode.ret)
        (programLink (funIndex := none) out.installedProgram) = some (.retMany [CoreToFullSsa.operand out.params out.wrapperCode.boxedId]) := by
      simp [CoreToFullSsa.term, out.wrapperCode.retShape]
    rw [shape] at low3
    rw [← Option.some.inj low3]

theorem AppliedOne.params_small : out.params.length < 2 ^ 32 := by
  obtain ⟨entry, _, count⟩ := out.wrapperCode.paramsCount
  change out.wrapperCode.params.val.length < 2 ^ 32
  rw [count, UScalar.cast_val_eq]
  exact Nat.mod_lt _ (by decide)

/-- The wrapper's values are numbered by position. -/
theorem AppliedOne.wrapper_id {k : Nat} {id : ssa.ValId}
    (at_ : (out.wrapperCode.params.val ++ out.wrapperCode.results.val ++ [out.wrapperCode.boxedId])[k]? = some id)
    (small : k < 2 ^ 32) : id.val = k := by
  rw [out.wrapperCode.ids k id at_, Nat.mod_eq_of_lt small]

theorem AppliedOne.param_val {j : Nat} (inside : j < out.params.length) : out.params[j].val = j := by
  apply out.wrapper_id (k := j) _ (by have := out.params_small; omega)
  rw [List.append_assoc, List.getElem?_append_left inside, List.getElem?_eq_getElem inside]

/-- **The wrapper's `r`-th parameter sits in register `r`.** -/
theorem AppliedOne.param_slot {r : Nat} (inside : r < out.params.length) :
    CoreToFullSsa.slot out.params out.params[r] = r := by
  unfold CoreToFullSsa.slot
  have found : out.params.idxOf? out.params[r] = some r := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨inside, rfl, fun j before same => ?_⟩
    have vals := congrArg (fun v : ssa.ValId => v.val) same
    rw [out.param_val (by omega), out.param_val inside] at vals
    omega
  rw [found]

theorem AppliedOne.result_val (room : out.wrapper.val_types.val.length ≤ 2 ^ 32) {k : Nat}
    (inside : k < out.wrapperCode.results.val.length) :
    out.wrapperCode.results.val[k].val = out.params.length + k := by
  have small : out.params.length + k < 2 ^ 32 := by
    have types := out.wrapperCode.typesLength
    change out.wrapperCode.params.val.length + k < 2 ^ 32
    omega
  apply out.wrapper_id (k := out.params.length + k) _ small
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using inside)]
  simp

theorem AppliedOne.result_slot (room : out.wrapper.val_types.val.length ≤ 2 ^ 32) {k : Nat}
    (inside : k < out.wrapperCode.results.val.length) :
    CoreToFullSsa.slot out.params out.wrapperCode.results.val[k] = out.params.length + (out.params.length + k) := by
  unfold CoreToFullSsa.slot
  have missing : out.params.idxOf? out.wrapperCode.results.val[k] = none := by
    rw [List.idxOf?_eq_none_iff, List.mem_iff_getElem]
    rintro ⟨j, inJ, same⟩
    have vals := congrArg (fun v : ssa.ValId => v.val) same
    rw [out.param_val inJ, out.result_val room inside] at vals
    omega
  rw [missing, out.result_val room inside]

theorem AppliedOne.result_slots_at (room : out.wrapper.val_types.val.length ≤ 2 ^ 32) {k : Nat}
    (inside : k < out.resultSlots.length) :
    out.resultSlots[k] = out.params.length + (out.params.length + k) := by
  simp only [AppliedOne.resultSlots, List.getElem_map]
  exact out.result_slot room (by simpa using inside)

/-- Writing increasing registers and reading them back. -/
theorem writeMany_read_back {dsts : List Nat} {values : List FullVal} {regs regs' : RegFile}
    (increasing : ∀ (i j : Nat) (hi : i < dsts.length) (hj : j < dsts.length), i < j → dsts[i] < dsts[j])
    (written : regs.writeMany dsts values = some regs') : dsts.mapM regs' = some values := by
  induction dsts generalizing values regs with
  | nil =>
    cases values with
    | nil => rfl
    | cons => simp [RegFile.writeMany] at written
  | cons d rest ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons v vs =>
      simp only [RegFile.writeMany] at written
      have tailIncreasing : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length), i < j → rest[i] < rest[j] :=
        fun i j hi hj lt => by
          have shifted := increasing (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
          simpa only [List.getElem_cons_succ] using shifted
      have restRead := ih tailIncreasing written
      have keep : ∀ (xs : List Nat) (ws : List FullVal) (r r' : RegFile), d ∉ xs → r.writeMany xs ws = some r' →
          r' d = r d := by
        intro xs
        induction xs with
        | nil => intro ws r r' _ w; cases ws <;> simp_all [RegFile.writeMany]
        | cons x xs' ihx =>
          intro ws r r' notIn w
          cases ws with
          | nil => simp [RegFile.writeMany] at w
          | cons w0 ws' =>
            simp only [RegFile.writeMany] at w
            rw [ihx ws' _ _ (fun member => notIn (List.mem_cons_of_mem _ member)) w]
            simp only [RegFile.write]
            split
            · rename_i same
              subst same
              exact absurd List.mem_cons_self notIn
            · rfl
      have notIn : d ∉ rest := by
        intro member
        obtain ⟨j, hj, same⟩ := List.mem_iff_getElem.mp member
        have := increasing 0 (j + 1) (by simp) (by simpa using hj) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
        omega
      have headRead := keep rest vs _ _ notIn written
      simp only [RegFile.write, ite_true] at headRead
      simp [List.mapM_cons, headRead, restRead]

end BeamcProofs.Opt.Extracted.Sroa
