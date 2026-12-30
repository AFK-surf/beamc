import BeamcProofs.Opt.Extracted.SroaAppend
import BeamcProofs.Opt.Extracted.ProgramReplace
/-
  The program with the SROA wrapper installed lowers.

  After the worker is appended, the original function is replaced by the
  wrapper: same header, one block that calls the worker, allocates the tuple
  and returns it. The wrapper lowers at any base (`wrapper_lowering`). Its
  closure clauses are gone, but the worker keeps the original's, so with
  the consistent capture counts of a lowered program
  (`capture_consistent_of_lowering`) every closure keeps its signature
  (`installed_captures`), and the program with the wrapper installed lowers
  (`installed_lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

local elab "coreHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

/-- Each capture index has one capture count in the program. -/
def CaptureConsistent (p : ssa.SsaProgram) : Prop :=
  ∀ k n n', (k, n) ∈ captureCounts p → (k, n') ∈ captureCounts p → n = n'

/-- The parameter types of a function are passed in registers by the
reference worker call. -/
def RegisterParams (f : ssa.SsaFunction) : Prop :=
  ∃ reps, f.param_types.val.mapM (coreHelper% callRep) = some reps

theorem mem_captureCounts {r : ssa.SsaProgram} {pair : Nat × Nat} :
    pair ∈ captureCounts r ↔ ∃ h ∈ r.functions.val, pair ∈ makeFunPairs h := by
  unfold captureCounts
  exact List.mem_flatMap

theorem lookup_none {xs : List (Nat × Nat)} {k : Nat} (missing : xs.lookup k = none) (n : Nat) :
    (k, n) ∉ xs := by
  intro member
  obtain ⟨n', found⟩ := lookup_some_of_mem member
  rw [found] at missing
  cases missing

/-- Two lists with the same keys and one count per key look up alike. -/
theorem lookup_eq_of_keys {xs ys : List (Nat × Nat)}
    (keys : ∀ k n, (k, n) ∈ xs → ∃ n', (k, n') ∈ ys)
    (keys' : ∀ k n, (k, n) ∈ ys → ∃ n', (k, n') ∈ xs)
    (consistent : ∀ k n n', (k, n) ∈ xs → (k, n') ∈ ys → n = n') (k : Nat) : xs.lookup k = ys.lookup k := by
  cases hx : xs.lookup k with
  | none =>
    cases hy : ys.lookup k with
    | none => rfl
    | some n =>
      obtain ⟨n', member⟩ := keys' k n (lookup_mem hy)
      exact (lookup_none hx n' member).elim
  | some n =>
    obtain ⟨n', member⟩ := keys k n (lookup_mem hx)
    obtain ⟨n'', found⟩ := lookup_some_of_mem member
    rw [found, consistent k n n'' (lookup_mem hx) (lookup_mem found)]

/-- **Capture counts of a lowered program are consistent.** -/
theorem capture_consistent_of_lowering {p : ssa.SsaProgram} {external : Exports} {source : Program}
    (lowered : program (funIndex := none) p external = some source) : CaptureConsistent p := by
  have origin : ∀ {k n}, (k, n) ∈ captureCounts p → ∃ f ∈ p.functions.val, ∃ b ∈ f.blocks.val,
      ∃ (d : ssa.ValId) (id : ssa.FuncId) (free : alloc.vec.Vec ssa.ValId),
        ssa.SsaInstr.MakeFun d id free ∈ b.instrs.val ∧ id.val = k ∧ free.val.length = n := by
    intro k n member
    obtain ⟨f, fMember, inF⟩ := mem_captureCounts.mp member
    obtain ⟨b, bMember, inB⟩ := List.mem_flatMap.mp inF
    obtain ⟨x, xMember, pair⟩ := List.mem_filterMap.mp inB
    cases x <;> simp at pair
    rename_i d id free
    exact ⟨f, fMember, b, bMember, d, id, free, xMember, pair.1, pair.2⟩
  intro k n n' first second
  obtain ⟨f1, f1In, b1, b1In, d1, id1, free1, i1, idEq1, rfl⟩ := origin first
  obtain ⟨f2, f2In, b2, b2In, d2, id2, free2, i2, idEq2, rfl⟩ := origin second
  have sameId : id1 = id2 := UScalar.eq_of_val_eq (idEq1.trans idEq2.symm)
  subst sameId
  exact CoreToFullSsa.program_makeFun_consistent lowered f1In b1In i1 f2In b2In i2

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}

theorem AppliedOne.wrapper_pairs (out : AppliedOne p q fi arity) : makeFunPairs out.wrapper = [] := by
  simp [makeFunPairs, out.wrapperCode.blockShape, out.wrapperCode.instructionsShape]

theorem AppliedOne.original_at_appended (out : AppliedOne p q fi arity) :
    out.beforeCalls.val[fi.val]? = some out.original := by
  rw [out.appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp out.originalAt).1, out.originalAt]

theorem AppliedOne.installed_val (out : AppliedOne p q fi arity) :
    out.installed.val = out.beforeCalls.val.set fi.val out.wrapper := by
  rw [out.installedShape, alloc.vec.Vec.set_val_eq]

theorem AppliedOne.worker_installed (out : AppliedOne p q fi arity) :
    out.installed.val[p.functions.val.length]? = some out.worker := by
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  rw [out.installed_val, List.getElem?_set_ne (by omega), out.appended]
  simp

/-- **Installing the wrapper keeps every capture count**, given consistent
capture counts in the input. -/
theorem AppliedOne.installed_captures (out : AppliedOne p q fi arity) (consistent : CaptureConsistent p)
    (idx : Nat) :
    (captureCounts (replaced { p with functions := out.beforeCalls } fi out.wrapper)).lookup idx =
      (captureCounts { p with functions := out.beforeCalls }).lookup idx := by
  have inInput : ∀ {pair}, pair ∈ captureCounts { p with functions := out.beforeCalls } →
      pair ∈ captureCounts p := by
    intro pair member
    obtain ⟨h, hMember, inH⟩ := mem_captureCounts.mp member
    simp only [out.appended, List.mem_append, List.mem_singleton] at hMember
    rcases hMember with old | rfl
    · exact mem_captureCounts.mpr ⟨h, old, inH⟩
    · exact mem_captureCounts.mpr ⟨out.original, List.mem_of_getElem? out.originalAt, out.worker_pairs inH⟩
  have inInstalled : ∀ {pair},
      pair ∈ captureCounts (replaced { p with functions := out.beforeCalls } fi out.wrapper) →
      pair ∈ captureCounts { p with functions := out.beforeCalls } := by
    intro pair member
    obtain ⟨h, hMember, inH⟩ := mem_captureCounts.mp member
    simp only [alloc.vec.Vec.set_val_eq] at hMember
    rcases List.mem_or_eq_of_mem_set hMember with old | rfl
    · exact mem_captureCounts.mpr ⟨h, old, inH⟩
    · rw [out.wrapper_pairs] at inH
      cases inH
  apply lookup_eq_of_keys
  · intro k n member
    exact ⟨n, inInstalled member⟩
  · intro k n member
    obtain ⟨h, hMember, inH⟩ := mem_captureCounts.mp member
    have workerIn : out.worker ∈ (replaced { p with functions := out.beforeCalls } fi out.wrapper).functions.val := by
      show out.worker ∈ (out.beforeCalls.set fi out.wrapper).val
      rw [← out.installedShape]
      exact List.mem_of_getElem? out.worker_installed
    simp only [out.appended, List.mem_append, List.mem_singleton] at hMember
    rcases hMember with old | rfl
    · obtain ⟨j, atJ⟩ := List.getElem?_of_mem old
      by_cases atFi : j = fi.val
      · subst atFi
        rw [out.originalAt] at atJ
        cases Option.some.inj atJ
        have inWorker : (k, n) ∈ makeFunPairs out.worker := by
          obtain ⟨row, rowMember, inRow⟩ := List.mem_flatMap.mp inH
          obtain ⟨r, atRow⟩ := List.getElem?_of_mem rowMember
          have inside := (List.getElem?_eq_some_iff.mp atRow).1
          rw [← out.workerLength] at inside
          obtain ⟨edited, atEdited⟩ : ∃ edited, out.worker.blocks.val[r]? = some edited :=
            ⟨_, List.getElem?_eq_getElem inside⟩
          obtain ⟨source, atSource, _, instrs, _⟩ := out.worker_rows.rows r edited atEdited
          rw [atRow] at atSource
          cases Option.some.inj atSource
          exact List.mem_flatMap.mpr ⟨edited, List.mem_of_getElem? atEdited, by rw [instrs]; exact inRow⟩
        exact ⟨n, mem_captureCounts.mpr ⟨out.worker, workerIn, inWorker⟩⟩
      · have kept : h ∈ (replaced { p with functions := out.beforeCalls } fi out.wrapper).functions.val := by
          show h ∈ (out.beforeCalls.set fi out.wrapper).val
          rw [← out.installedShape]
          apply List.mem_of_getElem? (i := j)
          rw [out.installed_val]
          have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
          have jBound := (List.getElem?_eq_some_iff.mp atJ).1
          rw [List.getElem?_set_ne (Ne.symm atFi), out.appended, List.getElem?_append_left jBound, atJ]
        exact ⟨n, mem_captureCounts.mpr ⟨h, kept, inH⟩⟩
    · exact ⟨n, mem_captureCounts.mpr ⟨_, workerIn, inH⟩⟩
  · intro k n n' first second
    exact consistent k n n' (inInput (inInstalled first)) (inInput second)

theorem AppliedOne.wrapper_header (out : AppliedOne p q fi arity) :
    SameCallee (out.original, 0) (out.wrapper, 0) ∧ out.wrapper.id = out.original.id := by
  have meta_ := out.wrapperCode.metadata
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only) <;> rw [meta_]

theorem AppliedOne.installed_program (out : AppliedOne p q fi arity) :
    replaced { p with functions := out.beforeCalls } fi out.wrapper = { p with functions := out.installed } := by
  rw [out.installedShape]

/-- **The wrapper lowers** at any base, given the original's entry
parameters match its parameter types and pass in registers. -/
theorem AppliedOne.wrapper_lowering (out : AppliedOne p q fi arity) (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) (base : Nat) :
    ∃ code, function out.wrapper base (fun _ => none) (programLink (funIndex := none) { p with functions := out.installed }) =
      some code := by
  have wid : (UScalar.cast .U32 p.functions.len).val = p.functions.val.length := by
    rw [UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val]
    exact Nat.mod_eq_of_lt (by simpa using fits)
  have row : ({ p with functions := out.installed } : ssa.SsaProgram).functions.val[
      (UScalar.cast .U32 p.functions.len : ssa.FuncId).val]? = some out.worker := by
    show out.installed.val[(UScalar.cast .U32 p.functions.len).val]? = _
    rw [wid]
    exact out.worker_installed
  obtain ⟨pc, resolved⟩ := programLink_callee_of_function row out.workerId
  obtain ⟨entry, entryAt, count⟩ := out.wrapperCode.paramsCount
  obtain ⟨sameArity, small⟩ := entryArity entry entryAt
  have paramsLength : out.wrapperCode.params.val.length = out.original.param_types.val.length := by
    have small' : out.original.param_types.val.length < 2 ^ 32 := sameArity ▸ small
    rw [count, UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val, sameArity]
    exact Nat.mod_eq_of_lt (by simpa using small')
  have workerParams : out.worker.param_types = out.original.param_types := out.workerParameters
  obtain ⟨reps, reps_⟩ := registers
  have call := instr_worker_call (f := out.wrapper) (base := base) (entry := out.wrapperCode.params.val)
    (dsts := out.wrapperCode.results) (args := out.wrapperCode.params) resolved
    (by rw [out.workerHeader, out.wrapperCode.metadata])
    (by rw [out.workerHeader]; exact out.workerConv)
    (by rw [workerParams, paramsLength])
    (by rw [out.workerResults, List.length_replicate, out.wrapperCode.resultsCount])
    (by rw [workerParams]; exact reps_)
  unfold function
  rw [out.wrapperCode.blockShape]
  simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some, List.mapM_cons, List.mapM_nil]
  unfold block
  rw [out.wrapperCode.instructionsShape]
  simp only [List.mapM_cons, List.mapM_nil, call]
  simp [instr, term]

/-- **The program with the wrapper installed lowers**, given an original
whose entry parameters match its parameter types and pass in registers.
The capture counts of the lowered input are consistent. -/
theorem AppliedOne.installed_lowering (out : AppliedOne p q fi arity) (fits : p.functions.val.length < 2 ^ 32)
    (exportsKnown : ∀ m n a id, (programLink (funIndex := none) p).exportId m n a = some id → id.val < p.functions.val.length)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original)
    {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source) :
    ∃ target, program (funIndex := none) { p with functions := out.installed } external = some target := by
  obtain ⟨middle, middleLowered, _⟩ := out.appended_lowering fits exportsKnown lowered
  obtain ⟨header, ident⟩ := out.wrapper_header
  have replacedLowers := program_replace out.original_at_appended header ident
    (replace_closure_signatures out.original_at_appended header ident
      (out.installed_captures (capture_consistent_of_lowering lowered)))
    (fun base => by rw [out.installed_program]; exact out.wrapper_lowering fits entryArity registers base)
    middleLowered
  rw [out.installed_program] at replacedLowers
  exact replacedLowers

end BeamcProofs.Opt.Extracted.Sroa
