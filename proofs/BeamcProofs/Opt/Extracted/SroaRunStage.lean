import BeamcProofs.Opt.Extracted.SroaChainStage
import BeamcProofs.Opt.Extracted.SroaPlanLowering
import BeamcProofs.Opt.Extracted.SroaScopePlan
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
/-
  The whole production `sroa` run is a program stage.

  Along the actual plan sequence, every program lowers, is ready for the
  next plan (`PlanSequence.ready`), is scope-ready
  (`PlanSequence.scope_ready`) and keeps its rows' IDs, and each plan step
  is either no change or an application, a stage by
  `AppliedOne.application_sound`. With external entries that never name a
  PC of the program, every program lowers with the same entries, so the
  stages compose (`PlanSequence.sound`, `sroa_sound`), into a production
  stage with no callback (`ProductionOptStage.ofSroaVerified`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceExternalEntries FunctionIds)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (program)

variable {p : ssa.SsaProgram}

/-- **Every program along the actual plan sequence is reached by a stage**
from the input, lowered with the same external entries, and keeps its rows'
IDs. -/
theorem PlanSequence.sound {World : Type} (runtime : Runtime World) {plans : Slice witness.SroaReturnPlan}
    {callers : Callers} {i : Usize} {s : ssa.SsaProgram} (sequence : PlanSequence plans callers p i s)
    (room : ∀ {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    {external : Exports} (start : PlanReady (PlanTargets plans) external p) (ids : FunctionIds p)
    (scope : AllScopeReady p.functions) (none_ : NoFunctionEntries external) {source : Program}
    (lowP : program (funIndex := none) p external = some source) :
    ∃ target, program (funIndex := none) s external = some target ∧ ProgramPipelineSound runtime source target ∧ FunctionIds s := by
  induction sequence with
  | initial => exact ⟨source, lowP, .refl runtime source, ids⟩
  | @advance i j before after earlier step inc ih =>
    obtain ⟨middle, lowM, soundM, idsM⟩ := ih
    have later := PlanSequence.advance earlier step inc
    cases step with
    | skip same =>
      subst same
      exact ⟨middle, lowM, soundM, idsM⟩
    | @apply plan fi f _ _ _ planAt toFi read _ accepted applied =>
      obtain ⟨candidate⟩ := candidate_sound accepted
      obtain ⟨out⟩ := apply_one_production read candidate applied
      have ready := earlier.ready room start
      have fits := (room earlier).2
      have selectedFi : PlanTargets plans fi.val := ⟨_, _, planAt, by rw [toFi]⟩
      have local_ : CallersLocal before.functions fi out.original.mod_atom := by
        intro g member row rowMember dsts callee args fail inRow toCallee
        obtain ⟨h, at_, same⟩ := ready.selected g member row rowMember dsts callee args fail inRow
          (by rw [toCallee]; exact selectedFi)
        rw [toCallee, out.originalAt] at at_
        cases Option.some.inj at_
        exact same.symm
      have appReady : ApplicationReady before :=
        ⟨fits, ready.exportsKnown, fun f member => (ready.functions f member).1,
          fun f member => (ready.functions f member).2⟩
      have entries : ReferenceExternalEntries before external :=
        fun m n arity pc found => (none_ m n arity pc found).elim
      obtain ⟨external', final, lowQ, sound, _, idsQ, fixed⟩ :=
        out.application_sound runtime appReady idsM (capture_consistent_of_lowering lowM) ready.terms local_
          (earlier.scope_ready room scope) (room later).1 entries lowM
      rw [fixed none_] at lowQ
      exact ⟨final, lowQ, soundM.trans sound, idsQ⟩

/-- **The production `sroa` pass is a program stage.** For a lowered program
whose functions are ready and scope-ready, with `Term` projection
destinations, selected rows called only from their module, rows carrying
their IDs, and external entries that never name a PC of the program, the
actual `sroa` output lowers with the same entries to a program that refines
the input, given room for value ids and functions along its plan
sequence. -/
theorem sroa_sound {World : Type} (runtime : Runtime World) {q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} (start : PlanReady (PlanTargets plans) external p) (ids : FunctionIds p)
    (scope : AllScopeReady p.functions) (none_ : NoFunctionEntries external)
    (room : ∀ {callers : Callers} {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    {source : Program} (lowP : program (funIndex := none) p external = some source) :
    ∃ final, program (funIndex := none) q external = some final ∧ ProgramPipelineSound runtime source final := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  obtain ⟨final, lowQ, sound, _⟩ := sequence.sound runtime room start ids scope none_ lowP
  exact ⟨final, lowQ, sound⟩

end BeamcProofs.Opt.Extracted.Sroa

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Sroa

/-- **The verified `sroa` stage.** The production `sroa` pass on a lowered
program whose functions pass the verifier and are ready, with `Term`
projection destinations, selected rows called only from their module, rows
carrying their IDs, and external entries that never name a PC of the
program, is a production stage, with no callback, given room for value ids
and functions along its plan sequence. -/
theorem ProductionOptStage.ofSroaVerified {contract : ProgramPassContract} {p q : ssa.SsaProgram}
    {facts updated : opt.facts.Facts} {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (start : PlanReady (PlanTargets plans) external p) (ids : Gvn.FunctionIds p) (verified : AllVerified p)
    (none_ : NoFunctionEntries external)
    (room : ∀ {callers : Callers} {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32) :
    ProductionOptStage contract source target := by
  refine ⟨fun runtime _ => ?_⟩
  obtain ⟨final, lowQ, sound⟩ :=
    sroa_sound runtime run start ids (verified_scope_ready before verified) none_ room before
  cases Option.some.inj (lowQ.symm.trans after)
  exact sound

end BeamcProofs.Opt.FullPassSound
