import BeamcProofs.Opt.Extracted.SroaAssembly
import BeamcProofs.Opt.Extracted.ProgramAppend
import BeamcProofs.Opt.Extracted.FunctionShape
/-
  The program with the SROA worker appended lowers.

  The worker keeps the rows, instructions and value types of the original
  function and only changes its tuple returns, so it lowers wherever the
  original lowers (`worker_lowering`). Its closures are the original's, so
  appending it adds no capture count, and the program with the worker
  appended lowers with the tables of the input and the input's code as a
  prefix of every module (`appended_lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}

theorem AppliedOne.worker_id (out : AppliedOne p q fi arity) (fits : p.functions.val.length < 2 ^ 32) :
    out.worker.id.val = p.functions.val.length := by
  rw [out.workerId, UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val]
  exact Nat.mod_eq_of_lt (by simpa using fits)

theorem AppliedOne.worker_shape (out : AppliedOne p q fi arity) : SameShape out.original out.worker := by
  refine ⟨fun _ => .inl (by rw [out.workerHeader]), by rw [out.workerHeader], fun j => ?_⟩
  cases hw : out.worker.blocks.val[j]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp hw
    rw [out.workerLength] at outside
    rw [List.getElem?_eq_none_iff.mpr outside]
  | some row =>
    have inside := (List.getElem?_eq_some_iff.mp hw).1
    rw [out.workerLength] at inside
    obtain ⟨source, atSource⟩ : ∃ source, out.original.blocks.val[j]? = some source :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨edited, atWorker, worker⟩ := out.returnRows j source atSource
    rw [hw] at atWorker
    cases Option.some.inj atWorker
    rw [atSource]
    simp [worker.keeps_code.2.1]

theorem AppliedOne.worker_rows (out : AppliedOne p q fi arity) : RowsUpToReturns out.original out.worker := by
  refine ⟨fun j row atWorker => ?_, fun first atFirst => ?_⟩
  · have inside := (List.getElem?_eq_some_iff.mp atWorker).1
    rw [out.workerLength] at inside
    obtain ⟨source, atSource⟩ : ∃ source, out.original.blocks.val[j]? = some source :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨edited, atEdited, worker⟩ := out.returnRows j source atSource
    rw [atWorker] at atEdited
    cases Option.some.inj atEdited
    obtain ⟨_, params, instrs⟩ := worker.keeps_code
    refine ⟨source, atSource, params, instrs, ?_⟩
    cases worker with
    | retained => exact .inl rfl
    | elements => exact .inr ⟨_, rfl⟩
  · rw [List.head?_eq_getElem?] at atFirst ⊢
    obtain ⟨edited, atEdited, worker⟩ := out.returnRows 0 first atFirst
    exact ⟨edited, atEdited, worker.keeps_code.2.1⟩

/-- The closure clauses of one function. -/
abbrev makeFunPairs (f : ssa.SsaFunction) : List (Nat × Nat) :=
  f.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
    | .MakeFun _ id free => some (id.val, free.val.length)
    | _ => none

theorem AppliedOne.worker_pairs (out : AppliedOne p q fi arity) {pair : Nat × Nat}
    (member : pair ∈ makeFunPairs out.worker) : pair ∈ makeFunPairs out.original := by
  obtain ⟨row, rowMember, inRow⟩ := List.mem_flatMap.mp member
  obtain ⟨j, atWorker⟩ := List.getElem?_of_mem rowMember
  obtain ⟨source, atSource, _, instrs, _⟩ := out.worker_rows.rows j row atWorker
  exact List.mem_flatMap.mpr ⟨source, List.mem_of_getElem? atSource, by rw [← instrs]; exact inRow⟩

theorem lookup_some_of_mem {xs : List (Nat × Nat)} {k n : Nat} (member : (k, n) ∈ xs) :
    ∃ n', xs.lookup k = some n' := by
  induction xs with
  | nil => cases member
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    by_cases same : k = a
    · subst same
      exact ⟨b, by simp [List.lookup]⟩
    · rcases List.mem_cons.mp member with eq | later
      · cases eq
        exact (same rfl).elim
      · obtain ⟨n', found⟩ := ih later
        have differ : (k == a) = false := by simpa using same
        exact ⟨n', by simp [List.lookup, differ, found]⟩

theorem lookup_mem {xs : List (Nat × Nat)} {k n : Nat} (found : xs.lookup k = some n) : (k, n) ∈ xs := by
  induction xs with
  | nil => cases found
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    by_cases same : k = a
    · subst same
      simp [List.lookup] at found
      subst found
      exact List.mem_cons_self ..
    · have differ : (k == a) = false := by simpa using same
      simp only [List.lookup, differ] at found
      exact List.mem_cons_of_mem _ (ih found)

/-- Appending the worker adds no capture count. -/
theorem AppliedOne.append_captures (out : AppliedOne p q fi arity) (idx : Nat) :
    (captureCounts { p with functions := out.beforeCalls }).lookup idx = (captureCounts p).lookup idx := by
  have split : captureCounts { p with functions := out.beforeCalls } = captureCounts p ++ makeFunPairs out.worker := by
    unfold captureCounts
    simp [out.appended, List.flatMap_append]
    rfl
  rw [split, List.lookup_append]
  cases found : (captureCounts p).lookup idx with
  | some n => rfl
  | none =>
    cases extra : (makeFunPairs out.worker).lookup idx with
    | none => rfl
    | some n =>
      exfalso
      have inWorker : (idx, n) ∈ makeFunPairs out.worker := lookup_mem extra
      have inOriginal := out.worker_pairs inWorker
      have inProgram : (idx, n) ∈ captureCounts p := by
        unfold captureCounts
        exact List.mem_flatMap.mpr ⟨out.original, List.mem_of_getElem? out.originalAt, inOriginal⟩
      obtain ⟨n', hit⟩ := lookup_some_of_mem inProgram
      rw [hit] at found
      cases found

/-- **The worker lowers** at the end of its module, under the link of the
program with the worker appended. -/
theorem AppliedOne.worker_lowering (out : AppliedOne p q fi arity) (fits : p.functions.val.length < 2 ^ 32)
    {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source) :
    ∃ body, function out.worker (appendBase p out.worker.mod_atom.val) (fun _ => none)
      (programLink (funIndex := none) { p with functions := out.beforeCalls }) = some body := by
  obtain ⟨base, code, original⟩ := program_function_some lowered (List.mem_of_getElem? out.originalAt)
  obtain ⟨body, workerLowered⟩ := out.worker_shape.function_some out.worker_rows (base' := appendBase p
    out.worker.mod_atom.val) original
  exact ⟨body, function_extend (append_link_extends out.appended (out.worker_id fits)
    (by rw [out.workerHeader]; exact out.workerConv) out.append_captures) workerLowered⟩

/-- **The program with the worker appended lowers**, with the export,
closure and atom tables of the input, and the input's code as a prefix of
every module. -/
theorem AppliedOne.appended_lowering (out : AppliedOne p q fi arity) (fits : p.functions.val.length < 2 ^ 32)
    (exportsKnown : ∀ m n a id, (programLink (funIndex := none) p).exportId m n a = some id → id.val < p.functions.val.length)
    {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source) :
    ∃ target, program (funIndex := none) { p with functions := out.beforeCalls } external = some target ∧
      target.exports = source.exports ∧ target.funs = source.funs ∧ target.atomTable = source.atomTable ∧
      ∀ (m pc : Nat) (blk : Block), (source.blocks m)[pc]? = some blk → (target.blocks m)[pc]? = some blk := by
  obtain ⟨body, workerLowered⟩ := out.worker_lowering fits lowered
  exact program_append out.appended (out.worker_id fits) (by rw [out.workerHeader]; exact out.workerConv)
    out.append_captures
    ⟨out.original, List.mem_of_getElem? out.originalAt, by rw [out.workerHeader]⟩
    (fun m n a id found => by have := exportsKnown m n a id found; rw [out.worker_id fits]; omega)
    workerLowered lowered

end BeamcProofs.Opt.Extracted.Sroa
