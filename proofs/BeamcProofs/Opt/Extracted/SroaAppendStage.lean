import BeamcProofs.Opt.Extracted.ProgramExtendStage
import BeamcProofs.Opt.Extracted.SroaInstallStage
/-
  Appending the worker and installing the wrapper is a program stage.

  The program with the worker appended keeps the input's tables and its code
  as a prefix of every module (`AppliedOne.appended_lowering`), so it extends
  the input's code and refines it (`AppliedOne.append_sound`). Installing
  the wrapper refines the program with the worker appended (S-4d), and the
  two compose (`AppliedOne.append_install_sound`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink layout_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {World : Type} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- Every export entry of the input stays a placed entry once the worker is
appended. -/
theorem AppliedOne.appended_entries {external : Exports} (entries : ReferenceExternalEntries p external) :
    ReferenceExternalEntries out.appendedProgram external := by
  intro m n a pc found
  obtain ⟨f, placed⟩ := entries m n a pc found
  refine ⟨f, ?_⟩
  change (f, pc) ∈ moduleLayout { p with functions := out.beforeCalls } m
  rw [layout_append out.appended]
  exact List.mem_append_left _ placed

/-- **Appending the worker is a program stage.** -/
theorem AppliedOne.append_sound (fits : p.functions.val.length < 2 ^ 32)
    (exportsKnown : ∀ m n a id, (programLink (funIndex := none) p).exportId m n a = some id → id.val < p.functions.val.length)
    {external : Exports} {source middle : Program} (entries : ReferenceExternalEntries p external)
    (lowP : CoreToFullSsa.program (funIndex := none) p external = some source)
    (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some middle) (runtime : Runtime World) :
    ProgramPipelineSound runtime source middle := by
  obtain ⟨middle', lowM, exportsEq, funsEq, atoms, extends_⟩ := out.appended_lowering fits exportsKnown lowP
  have same : middle' = middle := Option.some.inj (lowM.symm.trans lowS)
  subst same
  exact extend_sound lowP entries extends_ exportsEq funsEq atoms lowS runtime

/-- **Appending the worker and installing the wrapper is a program stage.**
The program with the wrapper installed refines the input, given the
application's static conditions on the input. -/
theorem AppliedOne.append_install_sound (runtime : Runtime World) (ready : ApplicationReady p)
    (ids : FunctionIds p) (room : out.wrapper.val_types.val.length ≤ 2 ^ 32) (scopeReady : ScopeReady out.original)
    (consistent : CaptureConsistent p) {external : Exports} {source middle target : Program}
    (entries : ReferenceExternalEntries p external)
    (lowP : CoreToFullSsa.program (funIndex := none) p external = some source)
    (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some middle)
    (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target) :
    ProgramPipelineSound runtime source target := by
  have originalIn := List.mem_of_getElem? out.originalAt
  have install := out.install_sound lowS lowT runtime ids ready.fits (ready.entryArity _ originalIn)
    (ready.registers _ originalIn) room scopeReady consistent (out.appended_entries entries)
  exact (out.append_sound ready.fits ready.exportsKnown entries lowP lowS runtime).trans install

/-- **Along the production `sroa` pass, appending each worker and installing
its wrapper is a program stage.** For a lowered input whose functions all
pass the verifier, each application along the actual plan sequence turns a
ready program into one with the wrapper installed that refines it. -/
theorem sroa_append_install_stages {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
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
          ∀ (runtime : Runtime World) {external' : Exports} {source middle target : Program},
            ApplicationReady s → FunctionIds s → out.wrapper.val_types.val.length ≤ 2 ^ 32 → CaptureConsistent s →
            ReferenceExternalEntries s external' →
            CoreToFullSsa.program (funIndex := none) s external' = some source →
            CoreToFullSsa.program (funIndex := none) out.appendedProgram external' = some middle →
            CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external') = some target →
            ProgramPipelineSound runtime source target := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun earlier step => ?_⟩
  have scopeReady := earlier.scope_ready room (verified_scope_ready lowered verified)
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro runtime external' source middle target ready ids wrapperRoom consistent entries lowP lowS lowT
    exact out.append_install_sound runtime ready ids wrapperRoom (scopeReady _ (List.mem_of_getElem? out.originalAt))
      consistent entries lowP lowS lowT

end BeamcProofs.Opt.Extracted.Sroa
