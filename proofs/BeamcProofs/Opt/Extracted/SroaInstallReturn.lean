import BeamcProofs.Opt.Extracted.SroaInstallSteps
import BeamcProofs.Opt.Extracted.SroaInstallBody
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceReachable
/-
  The worker's return into the wrapper.

  Every return of the original returns one value whose tuple elements the
  worker returns instead. At such a return the source holds the original's
  `retMany` of the tuple, the target the installed worker's `retMany` of the
  elements (`AppliedOne.return_code`). The target's frame is wrapped, so its
  return writes the elements into the wrapper's result registers and
  resumes the wrapper's epilogue. The source stays at its return, whose
  tuple holds the same values by the return window
  (`AppliedOne.return_progress`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (MatchStep Steps SameProcess)
open BeamcProofs.Opt.Extracted.SroaLock (Related LockStep Stack RegLe)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {World : Type} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- The installed worker starts after the wrapper's four PCs. -/
theorem AppliedOne.workerTarget_after : out.base + 4 ≤ out.workerTarget := by
  have later := out.layout_after out.end_le_worker
  change out.layout out.original.mod_atom.val out.workerBase = _ at later
  change out.base + 4 ≤ out.layout out.original.mod_atom.val out.workerBase
  rw [later, out.wrapper_end]
  omega

/-- Reading registers that a larger file holds. -/
theorem mapM_le {α : Type} {xs : List α} {f g : α → Option FullVal} {ys : List FullVal}
    (le : ∀ x v, f x = some v → g x = some v) (mapped : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact mapped
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped ⊢
    obtain ⟨first, firstAt, others, othersAt, rfl⟩ := mapped
    exact ⟨first, le x first firstAt, others, ih othersAt, rfl⟩

/-- A wrapped stack has the wrapper's continuation on top. -/
theorem _root_.BeamcProofs.Opt.Extracted.SroaLock.Stack.wrapped {rel : Point → Point → Prop}
    {inWrap : Point → Point → Bool} {wrap : Continuation → Prop} {S T : List Continuation} (stack : Stack rel inWrap wrap true S T) :
    ∃ c rest, T = c :: rest ∧ wrap c ∧ Stack rel inWrap wrap false S rest := by
  cases stack with
  | wrap wrapped below => exact ⟨_, _, rfl, wrapped, below⟩

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target)
include lowS lowT

/-- **The code at a return of the original**: the source returns the
tuple, the installed worker its elements. -/
theorem AppliedOne.return_code (consistent : CaptureConsistent p)
    (code : ReferenceFunctionCode source out.original out.base)
    {row : Nat} {blk : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId}
    (rowAt : out.original.blocks.val[row]? = some blk) (isReturn : blk.term = .Return values) :
    ∃ value elems, opt.sroa.return_value blk.term = ok (true, some value) ∧
      opt.sroa.tuple_elems out.original out.candidate.definitions.deref value = ok (some elems) ∧
      (source.blocks out.module)[blockPc out.original out.base row + blk.instrs.val.length]? =
        some (.control (.retMany [CoreToFullSsa.operand code.entry.params.val value])) ∧
      (target.blocks out.module)[out.workerTarget +
          (blockPc out.original out.base row + blk.instrs.val.length - out.base)]? =
        some (.control (.retMany (elems.val.map (CoreToFullSsa.operand code.entry.params.val)))) := by
  obtain ⟨codeW, resolveW, linkW⟩ := out.worker_code lowS
  obtain ⟨rowW, rowWAt, ret⟩ := out.returnRows row blk rowAt
  cases ret with
  | retained kept =>
    exfalso
    rw [isReturn] at kept
    simp only [opt.sroa.return_value] at kept
    split at kept
    · obtain ⟨_, _, same⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp kept
      simp at same
    · simp at kept
  | @elements value values' elems isRet single elementsOk _ =>
    have returns : opt.sroa.return_value blk.term = ok (true, some value) := by
      rw [isRet]
      have first : values'.val[0]? = some value := by rw [single]; rfl
      simp [opt.sroa.return_value, alloc.vec.Vec.len, single, alloc.vec.Vec.index, Slice.index_usize]
      erw [first]
      split
      · simp
      · rename_i differ
        exact absurd rfl differ
    refine ⟨value, elems, returns, elementsOk, ?_, ?_⟩
    · obtain ⟨termS, readS, loweredS⟩ := code.terminator_at rowAt
      rw [isRet] at loweredS
      simp only [CoreToFullSsa.term, single, List.map_cons, List.map_nil, Option.some.injEq] at loweredS
      rw [loweredS]
      exact readS
    · obtain ⟨termW, readW, loweredW⟩ := codeW.terminator_at rowWAt
      have entries : codeW.entry.params = code.entry.params := by
        obtain ⟨first, firstAt, params⟩ := out.worker_rows.entry code.entry code.entryRead
        rw [Option.some.inj (codeW.entryRead.symm.trans firstAt), params]
      simp only [CoreToFullSsa.term, entries, Option.some.injEq] at loweredW
      rw [← loweredW] at readW
      have position := out.worker_blockPc out.base out.workerBase row
      have low := blockPc_ge out.original out.base row
      rw [out.worker_module, position] at readW
      have inside : out.base ≤ blockPc out.original out.base row + blk.instrs.val.length := by omega
      have atWorker : out.toWorker (blockPc out.original out.base row + blk.instrs.val.length) =
          out.workerBase + (blockPc out.original out.base row - out.base) + blk.instrs.val.length := by
        simp only [AppliedOne.toWorker]
        omega
      rw [← atWorker] at readW
      rw [out.worker_target lowS lowT consistent inside readW]
      show some (Block.control (Term.retMany
        ((elems.val.map (CoreToFullSsa.operand code.entry.params.val)).map id))) = _
      simp

/-- **A worker return progresses**: the target's worker returns into the
wrapper's continuation alone, reaching the epilogue with the values of the
tuple the source returns. -/
theorem AppliedOne.return_progress (ready : ScopeReady out.original) (consistent : CaptureConsistent p)
    (entries : ReferenceExternalEntries out.appendedProgram external)
    (room : out.wrapper.val_types.val.length ≤ 2 ^ 32) (runtime : Runtime World)
    {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related out.rel out.inWrap out.Wrapper s t) (inside : out.InOriginal s.frame.point)
    (moved : t.frame.point.pc = out.workerTarget + (s.frame.point.pc - out.base))
    {row : Nat} {blk : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId}
    (rowAt : out.original.blocks.val[row]? = some blk) (isReturn : blk.term = .Return values)
    (atReturn : s.frame.point.pc = blockPc out.original out.base row + blk.instrs.val.length) :
    out.Progress runtime source target out.rank s t := by
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at lowS
    (List.mem_of_getElem? out.original_at_appended) out.replacement.selected_locations.1
  obtain ⟨value, elems, returns, elementsOk, sourceCode, targetCode⟩ :=
    out.return_code lowS lowT consistent code rowAt isReturn
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  have tmodule : t.currentModule = out.module := by
    simp only [State.currentModule]; rw [sameModule]; exact inside.1
  have tpc : t.frame.point.pc =
      out.workerTarget + (blockPc out.original out.base row + blk.instrs.val.length - out.base) := by
    rw [moved, atReturn]
  have readStep : step runtime target t =
      execTerm runtime target t (.retMany (elems.val.map (CoreToFullSsa.operand code.entry.params.val))) := by
    unfold FullSsa.step
    rw [tmodule, tpc, targetCode]
    rfl
  have span := inside.2.2
  have low := inside.2.1
  have after := out.workerTarget_after
  cases readT : (elems.val.map (CoreToFullSsa.operand code.entry.params.val)).mapM (Operand.read t.frame.regs) with
  | none =>
    have stuck : step runtime target t = .stuck := by rw [readStep]; simp [FullSsa.execTerm, readT]
    refine ⟨by rw [stuck]; trivial, fun next => ?_⟩
    rw [stuck] at next
    cases next
  | some vals =>
    have stepT : step runtime target t = returnValues t vals := by
      rw [readStep]; simp [FullSsa.execTerm, readT]
    have wrapped : out.inWrap s.frame.point t.frame.point = true := by
      simp only [AppliedOne.inWrap, decide_eq_true_eq]
      refine ⟨inside, by rw [sameModule]; exact inside.1, by omega, ?_⟩
      show t.frame.point.pc < out.workerTarget + (out.originalEnd - out.base)
      omega
    have stack := related.stack
    rw [wrapped] at stack
    obtain ⟨c, rest, tstack, wrapC, restStack⟩ := stack.wrapped
    obtain ⟨cpoint, cdsts, chandlers⟩ := wrapC
    cases written : c.frame.regs.writeMany out.resultSlots vals with
    | none =>
      have stuck : step runtime target t = .stuck := by
        rw [stepT]; unfold FullMachine.returnValues; rw [tstack]; simp [cdsts, written]
      refine ⟨by rw [stuck]; trivial, fun next => ?_⟩
      rw [stuck] at next
      cases next
    | some regs =>
      let t' : State World := ⟨{ c.frame with regs }, rest, t.process⟩
      have stepT' : step runtime target t = .next [] t' := by
        rw [stepT]; unfold FullMachine.returnValues; rw [tstack]; simp [cdsts, written, t']
      -- The source returns the tuple of the same values.
      have targetRead : elems.val.mapM (fun v => t.frame.regs (CoreToFullSsa.slot code.entry.params.val v)) =
          some vals := by rw [← read_operands]; exact readT
      have sourceRead : elems.val.mapM (fun v => s.frame.regs (CoreToFullSsa.slot code.entry.params.val v)) =
          some vals := mapM_le (fun _ v found => related.frame.regs _ v found) targetRead
      obtain ⟨initial, args, run⟩ := reachable_reference_run out.original_at_appended lowS entries code link resolve
        rfl reached inside.1 ⟨low, span⟩
      obtain ⟨values', operandsRead, tupleRead⟩ := out.return_window ready code run rowAt returns elementsOk atReturn
      rw [sourceRead] at operandsRead
      cases Option.some.inj operandsRead
      have increasing : ∀ (i j : Nat) (hi : i < out.resultSlots.length) (hj : j < out.resultSlots.length), i < j →
          out.resultSlots[i] < out.resultSlots[j] := by
        intro i j hi hj lt
        rw [out.result_slots_at room hi, out.result_slots_at room hj]
        omega
      have readBack := writeMany_read_back increasing written
      have epilogue : out.Epilogue source s t' := by
        refine ⟨1, vals, CoreToFullSsa.operand code.entry.params.val value, le_rfl, by omega, cpoint,
          fun _ => ?_, fun three => by omega, ?_, ?_, restStack, related.process, related.saved,
          fun c' member => related.savedTarget c' (by rw [tstack]; exact List.mem_cons_of_mem _ member), chandlers⟩
        · simp only [AppliedOne.resultSlots, List.mapM_map] at readBack
          exact readBack
        · rw [inside.1, atReturn]; exact sourceCode
        · exact tupleRead
      have rankT : out.rank t = 4 := by
        unfold AppliedOne.rank
        have far : out.base + 3 < t.frame.point.pc := by omega
        have notAt : ∀ k, k ≤ 3 → t.frame.point ≠ ⟨out.module, out.base + k⟩ := by
          intro k small same
          rw [same] at far
          simp only at far
          omega
        have at0 : t.frame.point ≠ ⟨out.module, out.base⟩ := by simpa using notAt 0 (by omega)
        have isReturnPc : out.WorkerReturnPc t.frame.point := by
          refine ⟨row, blk, values, rowAt, isReturn, ?_⟩
          cases tp : t.frame.point with
          | mk m pc =>
            simp only [tp, State.currentModule] at tmodule tpc
            rw [tmodule, tpc]
        simp only [at0, notAt 1 (by omega), notAt 2 (by omega), notAt 3 (by omega), isReturnPc, ↓reduceIte]
      have rankT' : out.rank t' = 4 - 1 := out.rank_stage (t := t') (stage := 1) (by omega) (by omega) cpoint
      refine ⟨?_, fun next => ?_⟩
      · rw [stepT']
        exact ⟨[], s, .refl s, rfl, reached, .inr epilogue⟩
      · rw [stepT'] at next
        cases next
        exact ⟨0, [], s, .nil s, ⟨reached, .inr epilogue⟩, rfl, fun _ => by omega⟩

end Code

end BeamcProofs.Opt.Extracted.Sroa
