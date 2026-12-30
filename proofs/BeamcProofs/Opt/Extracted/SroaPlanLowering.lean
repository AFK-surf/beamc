import BeamcProofs.Opt.Extracted.SroaChainInvariants
/-
  Every program along the production `sroa` pass lowers.

  One application keeps the facts the next one needs: every function's
  entry parameters match its register-passed parameter types, projection
  destinations are `Term`, and every call of a selected row names a function
  of the caller's module (`AppliedOne.plan_ready`). So along the actual
  plan sequence every program lowers, given lowering and these facts on the
  input and room for value ids and functions along the run
  (`sroa_lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- Every function of the table is ready. -/
def AllReady (fs : Functions) : Prop := ∀ f ∈ fs.val, FunctionReady f

/-- What every program along the plan sequence keeps. -/
structure PlanReady (targets : Nat → Prop) (external : Exports) (p : ssa.SsaProgram) : Prop where
  lowers : ∃ source, program (funIndex := none) p external = some source
  exportsKnown : ∀ m n a id, (programLink (funIndex := none) p).exportId m n a = some id → id.val < p.functions.val.length
  functions : AllReady p.functions
  terms : TupleTerm p.functions
  selected : LocalTargets targets p.functions

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}

theorem AppliedOne.installed_modules (out : AppliedOne p q fi arity) {c : Nat} {h0 : ssa.SsaFunction}
    (at0 : p.functions.val[c]? = some h0) : ∃ h, out.installed.val[c]? = some h ∧ h.mod_atom = h0.mod_atom := by
  have inside := (List.getElem?_eq_some_iff.mp at0).1
  have appendedAt : out.beforeCalls.val[c]? = some h0 := by
    rw [out.appended, List.getElem?_append_left inside, at0]
  rw [out.installed_val, List.getElem?_set]
  split
  · rename_i same
    split
    · subst same
      rw [out.originalAt] at at0
      cases Option.some.inj at0
      exact ⟨out.wrapper, rfl, by rw [out.wrapperCode.metadata]⟩
    · rename_i outside
      rw [same] at outside
      exact absurd (List.getElem?_eq_some_iff.mp appendedAt).1 outside
  · exact ⟨h0, appendedAt, rfl⟩

theorem AppliedOne.installed_all_ready (out : AppliedOne p q fi arity) (ready : AllReady p.functions) :
    AllReady out.installed := by
  have originalIn := List.mem_of_getElem? out.originalAt
  obtain ⟨entries, ⟨reps, reps_⟩⟩ := ready _ originalIn
  intro g member
  rcases out.installed_member member with rfl | inP | rfl
  · refine ⟨fun entry at_ => ?_, reps, by rw [out.wrapperCode.metadata]; exact reps_⟩
    rw [out.wrapperCode.blockShape] at at_
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
    subst at_
    obtain ⟨entry0, entry0At, count⟩ := out.wrapperCode.paramsCount
    obtain ⟨sameArity, small⟩ := entries entry0 entry0At
    have lengthIs : out.wrapperCode.params.val.length = entry0.params.val.length := by
      rw [count, UScalar.cast_val_eq]
      simp only [alloc.vec.Vec.len_val]
      exact Nat.mod_eq_of_lt (by simpa using small)
    simp only
    rw [lengthIs, out.wrapperCode.metadata]
    exact ⟨sameArity, small⟩
  · exact ready g inP
  · refine ⟨fun entry at_ => ?_, reps, by rw [out.workerParameters]; exact reps_⟩
    obtain ⟨original, originalAt, params, _⟩ := out.worker_rows.rows 0 entry at_
    rw [params, out.workerParameters]
    exact entries original originalAt

theorem AppliedOne.installed_local (out : AppliedOne p q fi arity) {targets : Nat → Prop}
    (fits : p.functions.val.length < 2 ^ 32) (selected : LocalTargets targets p.functions) :
    LocalTargets targets out.installed := by
  have originalIn := List.mem_of_getElem? out.originalAt
  have widVal : (UScalar.cast .U32 p.functions.len : U32).val = p.functions.val.length := by
    rw [UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val]
    exact Nat.mod_eq_of_lt (by simpa using fits)
  intro g member row rowMember dsts callee args fail inRow target
  rcases out.installed_member member with rfl | inP | rfl
  · rcases out.wrapper_calls rowMember inRow with call | ⟨notCall, _⟩
    · simp only [ssa.SsaInstr.CallDirect.injEq] at call
      obtain ⟨_, rfl, _, _⟩ := call
      rw [widVal]
      exact ⟨out.worker, out.worker_installed, by rw [out.workerHeader, out.wrapperCode.metadata]⟩
    · exact (notCall dsts callee args fail rfl).elim
  · obtain ⟨h0, at0, same⟩ := selected g inP row rowMember dsts callee args fail inRow target
    obtain ⟨h, at_, sameH⟩ := out.installed_modules at0
    exact ⟨h, at_, sameH.trans same⟩
  · obtain ⟨original, originalMember, instrs⟩ := out.worker_row rowMember
    rw [instrs] at inRow
    obtain ⟨h0, at0, same⟩ := selected out.original originalIn original originalMember dsts callee args fail
      inRow target
    obtain ⟨h, at_, sameH⟩ := out.installed_modules at0
    exact ⟨h, at_, by rw [sameH, same, out.workerHeader]⟩

/-- **One application keeps the program ready for the next.** -/
theorem AppliedOne.plan_ready (out : AppliedOne p q fi arity) {targets : Nat → Prop} {external : Exports}
    (ready : PlanReady targets external p) (fits : p.functions.val.length < 2 ^ 32)
    (selectedFi : targets fi.val) (room : Room q.functions) :
    PlanReady targets external q := by
  obtain ⟨source, lowered⟩ := ready.lowers
  have originalIn := List.mem_of_getElem? out.originalAt
  have local_ : CallersLocal p.functions fi out.original.mod_atom := by
    intro g member row rowMember dsts callee args fail inRow toFi
    obtain ⟨h, at_, same⟩ := ready.selected g member row rowMember dsts callee args fail inRow
      (by rw [toFi]; exact selectedFi)
    rw [toFi, out.originalAt] at at_
    cases Option.some.inj at_
    exact same.symm
  have appReady : ApplicationReady p :=
    ⟨fits, ready.exportsKnown, fun f member => (ready.functions f member).1,
      fun f member => (ready.functions f member).2⟩
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  have widNe : (UScalar.cast .U32 p.functions.len : U32).val ≠ fi.val := by
    rw [UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val]
    rw [Nat.mod_eq_of_lt (by simpa using fits)]
    have lengths : p.functions.length = p.functions.val.length := rfl
    omega
  have installed := out.installed_ready appReady ready.terms local_ lowered
  have final := out.calls.ready widNe installed room
  have qShape := out.metadata
  refine ⟨out.output_lowering appReady ready.terms local_ room lowered, ?_, ?_, ?_, ?_⟩
  · intro m n a id found
    rw [qShape] at found
    have bound := ready.exportsKnown m n a id found
    have grows := out.calls.grows
    have longer : p.functions.val.length ≤ q.functions.val.length := by
      have : p.functions.val.length < out.installed.val.length := by
        rw [out.installed_val, List.length_set, out.appended]; simp
      obtain ⟨g, gAt⟩ : ∃ g, out.installed.val[p.functions.val.length]? = some g :=
        ⟨_, List.getElem?_eq_getElem this⟩
      obtain ⟨g', g'At, _⟩ := grows _ g gAt
      have := (List.getElem?_eq_some_iff.mp g'At).1
      omega
    omega
  · exact out.calls.preserve (p0 := p) (external := external) AllReady
      (fun edit chainReady roomC holds g member => by
        rcases edit.after_member member with rfl | old
        · exact edit.function_ready chainReady.terms roomC (holds _ (List.mem_of_getElem? edit.callerAt))
        · exact holds g old)
      widNe installed (out.installed_all_ready ready.functions) room
  · exact final.terms
  · exact out.calls.preserve (p0 := p) (external := external) (LocalTargets targets)
      (fun edit chainReady roomC holds =>
        edit.local_targets chainReady.terms roomC chainReady.local_ (edit.worker_at chainReady.worker) holds)
      widNe installed (out.installed_local fits ready.selected) room

/-- The rows the plans select. -/
def PlanTargets (plans : Slice witness.SroaReturnPlan) (c : Nat) : Prop :=
  ∃ (i : Nat) (plan : witness.SroaReturnPlan), plans.val[i]? = some plan ∧ (UScalar.cast .Usize plan.func).val = c

/-- **Every program along the actual plan sequence is ready, and lowers.** -/
theorem PlanSequence.ready {plans : Slice witness.SroaReturnPlan} {callers : Callers} {external : Exports}
    {i : Usize} {s : ssa.SsaProgram} (sequence : PlanSequence plans callers p i s)
    (room : ∀ {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    (start : PlanReady (PlanTargets plans) external p) : PlanReady (PlanTargets plans) external s := by
  induction sequence with
  | initial => exact start
  | @advance i j before after earlier step inc ih =>
    have readyBefore := ih
    have later := PlanSequence.advance earlier step inc
    cases step with
    | skip same => rw [same]; exact readyBefore
    | apply planAt toFi read _ accepted applied =>
      obtain ⟨candidate⟩ := candidate_sound accepted
      obtain ⟨out⟩ := apply_one_production read candidate applied
      exact out.plan_ready readyBefore (room earlier).2 ⟨_, _, planAt, by rw [← toFi]⟩ (room later).1

/-- **The production `sroa` pass lowers.** For a lowered program whose
functions are ready, with `Term` projection destinations and selected rows
called only from their module, the actual `sroa` output lowers, given room
for value ids and functions along its plan sequence. -/
theorem sroa_lowering {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} (start : PlanReady (PlanTargets plans) external p)
    (room : ∀ {callers : Callers} {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32) :
    ∃ target, program (funIndex := none) q external = some target := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  exact (sequence.ready room start).lowers

end BeamcProofs.Opt.Extracted.Sroa
