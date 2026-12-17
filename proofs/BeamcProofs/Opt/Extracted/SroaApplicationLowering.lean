import BeamcProofs.Opt.Extracted.SroaChainLowering
import BeamcProofs.Opt.Extracted.SroaStepLowering
/-
  The output of one SROA application lowers.

  After the worker is appended and the wrapper installed, the program is
  ready for the call edits (`AppliedOne.installed_ready`): projection
  destinations are `Term`, the wrapper's callers are in its module, the
  worker sits at its row with the wrapper's parameters, and the wrapper keeps
  them. The call edits keep that, so the output lowers
  (`AppliedOne.output_lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}

theorem AppliedOne.wrapper_calls (out : AppliedOne p q fi arity) {row : ssa.SsaBlock}
    (rowMember : row ∈ out.wrapper.blocks.val) {x : ssa.SsaInstr} (member : x ∈ row.instrs.val) :
    x = .CallDirect out.wrapperCode.results (UScalar.cast .U32 p.functions.len) out.wrapperCode.params none ∨
      (∀ dsts callee args fail, x ≠ .CallDirect dsts callee args fail) ∧
      (∀ dst src index, x ≠ .TupleGet dst src index) := by
  rw [out.wrapperCode.blockShape] at rowMember
  simp only [List.mem_singleton] at rowMember
  subst rowMember
  simp only [out.wrapperCode.instructionsShape, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  · exact .inr ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem AppliedOne.installed_member (out : AppliedOne p q fi arity) {g : ssa.SsaFunction}
    (member : g ∈ out.installed.val) : g = out.wrapper ∨ g ∈ p.functions.val ∨ g = out.worker := by
  rw [out.installed_val] at member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · rw [out.appended] at old
    simp only [List.mem_append, List.mem_singleton] at old
    rcases old with inP | isWorker
    · exact .inr (.inl inP)
    · exact .inr (.inr isWorker)
  · exact .inl new

/-- A worker row has an original row with the same instructions. -/
theorem AppliedOne.worker_row (out : AppliedOne p q fi arity) {row : ssa.SsaBlock}
    (rowMember : row ∈ out.worker.blocks.val) :
    ∃ original ∈ out.original.blocks.val, row.instrs = original.instrs := by
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem rowMember
  obtain ⟨original, originalAt, _, instrs, _⟩ := out.worker_rows.rows j row atJ
  exact ⟨original, List.mem_of_getElem? originalAt, instrs⟩

/-- **The program with the wrapper installed is ready for the call edits.** -/
theorem AppliedOne.installed_ready (out : AppliedOne p q fi arity) (ready : ApplicationReady p)
    (terms : TupleTerm p.functions) (local_ : CallersLocal p.functions fi out.original.mod_atom)
    {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source) :
    ChainReady p external fi p.functions.len out.original.mod_atom out.original.param_types arity out.installed := by
  have originalIn := List.mem_of_getElem? out.originalAt
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  have widVal : (UScalar.cast .U32 p.functions.len : U32).val = p.functions.val.length := by
    rw [UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val]
    exact Nat.mod_eq_of_lt (by simpa using ready.fits)
  refine ⟨out.installed_lowering ready.fits ready.exportsKnown
      (ready.entryArity _ originalIn) (ready.registers _ originalIn) lowered, ?_, ?_, ?_, ?_⟩
  · intro g member row rowMember dst src index inRow
    rcases out.installed_member member with rfl | inP | rfl
    · rcases out.wrapper_calls rowMember inRow with call | ⟨_, notGet⟩
      · cases call
      · exact (notGet dst src index rfl).elim
    · exact terms g inP row rowMember dst src index inRow
    · obtain ⟨original, originalMember, instrs⟩ := out.worker_row rowMember
      rw [instrs] at inRow
      have typed := terms out.original originalIn original originalMember dst src index inRow
      rw [out.workerHeader]
      exact typed
  · intro g member row rowMember dsts callee args fail inRow toFi
    rcases out.installed_member member with rfl | inP | rfl
    · rcases out.wrapper_calls rowMember inRow with call | ⟨notCall, _⟩
      · simp only [ssa.SsaInstr.CallDirect.injEq] at call
        obtain ⟨_, rfl, _, _⟩ := call
        rw [widVal] at toFi
        omega
      · exact (notCall dsts callee args fail rfl).elim
    · exact local_ g inP row rowMember dsts callee args fail inRow toFi
    · rw [out.workerHeader]
  · obtain ⟨reps, reps_⟩ := ready.registers _ originalIn
    refine ⟨out.worker, by rw [widVal]; exact out.worker_installed, out.workerId, out.workerConv,
      by rw [out.workerHeader], by rw [out.workerResults, List.length_replicate], out.workerParameters,
      reps, by rw [out.workerParameters]; exact reps_⟩
  · intro f at_
    rw [out.installed_val, List.getElem?_set_self (List.getElem?_eq_some_iff.mp out.original_at_appended).1] at at_
    cases Option.some.inj at_
    rw [out.wrapperCode.metadata]

/-- **The output of one application lowers**, given the static conditions on
its input and room for the fresh results in its output. -/
theorem AppliedOne.output_lowering (out : AppliedOne p q fi arity) (ready : ApplicationReady p)
    (terms : TupleTerm p.functions) (local_ : CallersLocal p.functions fi out.original.mod_atom)
    (room : Room q.functions) {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source) :
    ∃ target, program (funIndex := none) q external = some target := by
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  have widNe : (UScalar.cast .U32 p.functions.len : U32).val ≠ fi.val := by
    rw [UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val]
    rw [Nat.mod_eq_of_lt (by simpa using ready.fits)]
    have lengths : p.functions.length = p.functions.val.length := rfl
    omega
  have final := out.calls.ready widNe (out.installed_ready ready terms local_ lowered) room
  obtain ⟨target, loweredQ⟩ := final.lowers
  rw [← out.metadata] at loweredQ
  exact ⟨target, loweredQ⟩

/-- **Every production application keeps the program lowering.** Along the
actual plan sequence of `sroa`, each plan step either leaves the program
unchanged or is an application whose output lowers whenever its input
lowers, is ready, has `Term` projection destinations and callers of the
selected function in its module, and its output leaves room for the fresh
results. -/
theorem sroa_output_lowering {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {before after : ssa.SsaProgram}, PlanStep plans callers i before after →
        after = before ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne before after fi arity),
          ∀ {external : Exports} {source : Program}, ApplicationReady before → TupleTerm before.functions →
            CallersLocal before.functions fi out.original.mod_atom → Room after.functions →
            program (funIndex := none) before external = some source → ∃ target, program (funIndex := none) after external = some target := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    exact .inr ⟨_, _, out, fun ready terms local_ room lowered =>
      out.output_lowering ready terms local_ room lowered⟩

end BeamcProofs.Opt.Extracted.Sroa
