import BeamcProofs.Opt.Extracted.SroaInstallReturn
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
/-
  Installing a wrapper is a program stage.

  At the original's entry the target runs the wrapper's call to the worker
  alone, landing at the worker's entry with the wrapper's continuation
  below (`AppliedOne.prologue_progress`). At a converted return the worker
  returns its values into that continuation alone; the source still sits at
  its return, whose tuple holds the same values by the return window
  (`AppliedOne.return_progress`). Every other pair steps in lockstep or in
  the epilogue, and each target step alone lowers the rank
  (`AppliedOne.install_progress`). So installing the wrapper refines finite
  and infinite traces of every exported call (`AppliedOne.install_sound`).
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

/-- Each element a successful `mapM` returns comes from its input. -/
theorem mapM_getElem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (mapped : xs.mapM f = some ys) {r : Nat} {y : β} (at_ : ys[r]? = some y) :
    ∃ inside : r < xs.length, f xs[r] = some y := by
  induction xs generalizing ys r with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
    subst mapped
    simp at at_
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨first, firstAt, others, othersAt, rfl⟩ := mapped
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      exact ⟨by simp, firstAt⟩
    | succ r =>
      simp only [List.getElem?_cons_succ] at at_
      obtain ⟨inside, found⟩ := ih othersAt at_
      exact ⟨by simp; omega, found⟩

theorem AppliedOne.rank_le {t : State World} (notEntry : t.frame.point ≠ ⟨out.module, out.base⟩) :
    out.rank t ≤ 4 := by
  unfold AppliedOne.rank
  simp only [notEntry, ↓reduceIte]
  repeat' split
  all_goals omega

theorem AppliedOne.rank_entry {t : State World} (atEntry : t.frame.point = ⟨out.module, out.base⟩) :
    out.rank t = 5 := by
  unfold AppliedOne.rank
  simp [atEntry]

/-- **The wrapper's prologue progresses**: the target alone calls the
worker, landing at its entry wrapped. -/
theorem AppliedOne.prologue_progress (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) {external : Exports} {source target : Program}
    (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram external = some target) (runtime : Runtime World)
    {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related out.rel out.inWrap out.Wrapper s t) (atEntry : s.frame.point = ⟨out.module, out.base⟩)
    (tpc : t.frame.point.pc = out.base) :
    out.Progress runtime source target out.rank s t := by
  obtain ⟨reps, c0, _⟩ := out.wrapper_code ids fits entryArity registers lowT
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  have tpoint : t.frame.point = ⟨out.module, out.base⟩ := by
    rw [atEntry] at sameModule
    cases tp : t.frame.point with
    | mk m pc =>
      simp only [tp] at sameModule tpc
      simp [sameModule, tpc]
  have module : t.currentModule = out.module := by simp [State.currentModule, tpoint]
  have stepT : step runtime target t = execTerm runtime target t (.callWorker out.workerTarget reps
      (out.params.map (CoreToFullSsa.operand out.params)) (.keepMany out.resultSlots)) := by
    unfold FullSsa.step
    rw [module, tpc, c0]
    rfl
  have lt := out.base_lt_end
  have after := out.workerTarget_after
  cases readT : (out.params.map (CoreToFullSsa.operand out.params)).mapM (Operand.read t.frame.regs) with
  | none =>
    have stuck : step runtime target t = .stuck := by rw [stepT]; simp [FullSsa.execTerm, readT]
    refine ⟨by rw [stuck]; trivial, fun next => ?_⟩
    rw [stuck] at next
    cases next
  | some values =>
    by_cases accepted : CallRep.acceptsAll reps values = true
    · let charged := (t.charge runtime 1).2
      let wrapperCont : Continuation := ⟨charged.advance.frame, 0, some out.resultSlots, none⟩
      let t' : State World := ⟨⟨⟨charged.currentModule, out.workerTarget⟩, fun reg => values[reg]?, [], none⟩,
        wrapperCont :: charged.stack, charged.process⟩
      have tmod' : t'.frame.point.modAtom = out.module := module
      have stepT' : step runtime target t = .next ((t.charge runtime 1).1 ++ []) t' := by
        rw [stepT]
        simp only [FullSsa.execTerm, readT, accepted, ↓reduceIte]
        rfl
      have regs : RegLe (fun reg => values[reg]?) s.frame.regs := by
        intro r v found
        rw [read_operands] at readT
        obtain ⟨inside, read⟩ := mapM_getElem readT found
        rw [out.param_slot inside] at read
        exact related.frame.regs r v read
      have inOriginal : out.InOriginal s.frame.point := by rw [atEntry]; exact ⟨rfl, le_rfl, lt⟩
      have hereFlat : out.inWrap s.frame.point t.frame.point = false := by
        simp only [AppliedOne.inWrap, decide_eq_false_iff_not, not_and]
        intro _ ⟨_, low, _⟩
        rw [tpoint] at low
        simp only at low
        omega
      have nextFlat : out.inWrap s.frame.point t'.frame.point = true := by
        simp only [AppliedOne.inWrap, decide_eq_true_eq]
        refine ⟨inOriginal, tmod', le_rfl, ?_⟩
        show out.workerTarget < out.workerTarget + (out.originalEnd - out.base)
        omega
      have paired : out.Paired runtime source s t' := by
        refine ⟨reached, .inl ⟨⟨?_, ?_, regs, related.frame.handlers, rfl⟩, ?_, ?_, related.saved, ?_⟩⟩
        · refine ⟨by rw [tmod', atEntry], .inr (.inl ⟨inOriginal, ?_⟩)⟩
          show out.workerTarget = out.workerTarget + (s.frame.point.pc - out.base)
          rw [atEntry]
          simp
        · rw [tmod', atEntry]
        · rw [nextFlat]
          have stack := related.stack
          rw [hereFlat] at stack
          refine .wrap ⟨?_, rfl, related.frame.targetHandlers⟩ stack
          simp [wrapperCont, charged, State.advance, State.atPc, State.charge, tpoint]
        · have charged' := related.chargeTarget (runtime := runtime) 1
          exact charged'.process
        · intro c member
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨related.frame.targetHandlers, rfl⟩
          · exact related.savedTarget c later
      have erased : eraseInternalEvents ((t.charge runtime 1).1 ++ []) = [] := by
        rw [List.append_nil]
        exact SinkLock.charge_erased runtime t 1
      have lower : out.rank t' < out.rank t := by
        rw [out.rank_entry tpoint]
        have := out.rank_le (t := t') (by simp [t']; omega)
        omega
      refine ⟨?_, fun next => ?_⟩
      · rw [stepT']
        exact ⟨[], s, .refl s, by rw [erased]; rfl, paired⟩
      · rw [stepT'] at next
        cases next
        exact ⟨0, [], s, .nil s, paired, by rw [erased]; rfl, fun _ => lower⟩
    · have stuck : step runtime target t = .stuck := by
        rw [stepT]
        simp [FullSsa.execTerm, readT, accepted]
      refine ⟨by rw [stuck]; trivial, fun next => ?_⟩
      rw [stuck] at next
      cases next

section Stage

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target)
include lowS lowT

/-- **Every pair progresses**: outside the original and in its body the
two programs step in lockstep, and the wrapper's prologue, a worker return
and the epilogue make target steps alone that lower the rank. -/
theorem AppliedOne.install_progress (ids : FunctionIds p) (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) (room : out.wrapper.val_types.val.length ≤ 2 ^ 32)
    (ready : ScopeReady out.original) (consistent : CaptureConsistent p)
    (entries : ReferenceExternalEntries out.appendedProgram external) (runtime : Runtime World)
    {s t : State World} (paired : out.Paired runtime source s t) :
    out.Progress runtime source target out.rank s t := by
  obtain ⟨reached, related | epilogue⟩ := paired
  · obtain ⟨_, kind⟩ := related.frame.point
    rcases kind with ⟨outside, moved⟩ | ⟨inside, moved⟩ | ⟨inModule, atBase, tpc⟩
    · exact out.lock_progress out.rank reached
        (out.outside_lock lowS lowT consistent entries runtime related outside moved)
    · by_cases atReturn : ∃ row blk values, out.original.blocks.val[row]? = some blk ∧ blk.term = .Return values ∧
          s.frame.point.pc = blockPc out.original out.base row + blk.instrs.val.length
      · obtain ⟨row, blk, values, rowAt, isReturn, atPc⟩ := atReturn
        exact out.return_progress lowS lowT ready consistent entries room runtime reached related inside moved rowAt
          isReturn atPc
      · refine out.lock_progress out.rank reached (out.body_lock lowS lowT consistent entries runtime related inside moved ?_)
        intro row blk values rowAt isReturn same
        exact atReturn ⟨row, blk, values, rowAt, isReturn, same⟩
    · have atEntry : s.frame.point = ⟨out.module, out.base⟩ := by
        cases sp : s.frame.point with
        | mk m pc =>
          simp only [sp] at inModule atBase
          rw [inModule, atBase]
      exact out.prologue_progress ids fits entryArity registers lowT runtime reached related atEntry tpc
  · exact out.epilogue_progress ids fits entryArity registers lowT runtime reached epilogue

/-- **Installing the wrapper is a program stage.** The program with the
wrapper installed refines finite and infinite traces of every exported call
of the program with the worker appended; preemption comes from its
reference lowering. -/
theorem AppliedOne.install_sound (runtime : Runtime World) (ids : FunctionIds p)
    (fits : p.functions.val.length < 2 ^ 32)
    (entryArity : ∀ entry, out.original.blocks.val[0]? = some entry →
      entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32)
    (registers : RegisterParams out.original) (room : out.wrapper.val_types.val.length ≤ 2 ^ 32)
    (ready : ScopeReady out.original) (consistent : CaptureConsistent p)
    (entries : ReferenceExternalEntries out.appendedProgram external) :
    ProgramPipelineSound runtime source target := by
  obtain ⟨exportsRel, _, atoms, exportsEq⟩ := out.install_tables lowS lowT consistent entries
  have funsEq := (out.replacement.reference_tables out.relocates (out.linked_closures consistent) lowS lowT).2.1
  have progress := fun {s t : State World} (paired : out.Paired runtime source s t) =>
    out.install_progress lowS lowT ids fits entryArity registers room ready consistent entries runtime paired
  have start : ∀ (call : ExportedCall) (process : Process World) {t s : Point}, call.ValidFor source →
      call.entry target = some t → call.entry source = some s →
      out.Paired runtime source (State.initial s process call.args) (State.initial t process call.args) := by
    intro call process t s valid targetEntry sourceEntry
    have reached := ProgramReachable.entry (runtime := runtime) call process s valid sourceEntry
    unfold ExportedCall.entry at targetEntry sourceEntry
    split at targetEntry
    · rename_i accepted
      simp only [accepted, ↓reduceIte] at sourceEntry
      split at targetEntry
      · rename_i pc' found
        cases targetEntry
        obtain ⟨pc, sourceFound, rel, flat⟩ := (exportsRel _ _ _).1 pc' found
        rw [sourceFound] at sourceEntry
        cases sourceEntry
        refine ⟨reached, .inl ⟨⟨rel, rfl, fun _ _ found => found, rfl, rfl⟩, ?_, rfl, fun c member => by
          simp [State.initial] at member, fun c member => by simp [State.initial] at member⟩⟩
        simp only [State.initial]
        rw [flat]
        exact .nil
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
    exact ProgramSimulation.observable_trace_refines_paired runtime source target (out.Paired runtime source) _ _
      (start call process valid targetEntry sourceEntry) fun s t _ paired => (progress paired).1
  · intro _ call process t s valid targetEntry sourceEntry
    exact infinite_refines_of_paired_stutter (related := out.Paired runtime source) (rank := fun t _ => out.rank t)
      (start call process valid targetEntry sourceEntry) fun s t _ paired output t' stepT => (progress paired).2 stepT

end Stage

/-- **Along the production `sroa` pass, installing each wrapper is a
program stage.** For a lowered input whose functions all pass the verifier,
each application along the actual plan sequence installs its wrapper as a
program stage, given the wrapper's static facts. -/
theorem sroa_install_stages {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} {input : Program} (lowered : CoreToFullSsa.program (funIndex := none) p external = some input)
    (verified : AllVerified p)
    (room : ∀ {callers : Callers} {j : Usize} {s : ssa.SsaProgram}, PlanSequence plans callers p j s →
      Room s.functions ∧ s.functions.val.length < 2 ^ 32) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {j : Usize} {s s' : ssa.SsaProgram}, PlanSequence plans callers p j s → PlanStep plans callers j s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          ∀ (runtime : Runtime World) {external' : Exports} {source target : Program},
            CoreToFullSsa.program (funIndex := none) out.appendedProgram external' = some source →
            CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external') = some target →
            FunctionIds s →
            (∀ entry, out.original.blocks.val[0]? = some entry →
              entry.params.val.length = out.original.param_types.val.length ∧ entry.params.val.length < 2 ^ 32) →
            RegisterParams out.original → out.wrapper.val_types.val.length ≤ 2 ^ 32 → CaptureConsistent s →
            ReferenceExternalEntries out.appendedProgram external' → ProgramPipelineSound runtime source target := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun earlier step => ?_⟩
  have ready := earlier.scope_ready room (verified_scope_ready lowered verified)
  have fits := (room earlier).2
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro runtime external' source target lowS lowT ids entryArity registers wrapperRoom consistent entries
    exact out.install_sound lowS lowT runtime ids fits entryArity registers wrapperRoom
      (ready _ (List.mem_of_getElem? out.originalAt)) consistent entries

end BeamcProofs.Opt.Extracted.Sroa
