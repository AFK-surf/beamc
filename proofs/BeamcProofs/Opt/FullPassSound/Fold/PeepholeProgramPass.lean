import BeamcProofs.Opt.FullPassSound.Fold.PeepholeCanonical
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPassUnder
import BeamcProofs.Opt.FullPassSound.Licm.PrefixSimulation
import BeamcProofs.Opt.FullPassSound.Licm.ReferenceUnblocked

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open Licm (BeforePairedStep simulateWithTargetPrefixes)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program} {external : Exports}
  {coordinates : PeepholeCoordinates run}

/-- At the last operation of a target chunk, the source may skip erased
instructions before matching that operation. The target can then run the
silent prefix of its next chunk. -/
structure PeepholeReplay (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) where
  verified : ssa.verify.verify_code run.original = ok 0#u8
  codeFit : instructionCount run.original.blocks.val < 2 ^ 32
  tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32
  tableWithin : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length
  ready : State World → State World → Prop
  prepare : ∀ {t s}, PairedPeephole linked runtime s t →
    BeforePairedStep (step runtime target) ready (instructionCount run.updated.blocks.val) t s
  continuing : ∀ {t s t' trace}, ready t s → step runtime target t = .next trace t' →
    ∃ n earlier s', 0 < n ∧ Segment (step runtime source) s n earlier s' ∧
      PairedPeephole linked runtime s' t' ∧ eraseRuntimeEvents earlier = eraseRuntimeEvents trace
  finished : ∀ {t s trace final}, ready t s → step runtime target t = .done trace final →
    ∃ n earlier last s', Segment (step runtime source) s n earlier s' ∧
      step runtime source s' = .done last final ∧ eraseRuntimeEvents (earlier ++ last) = eraseRuntimeEvents trace

private def PeepholeReplay.reachableReady {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) (t s : State World) : Prop :=
  ProgramReachable runtime target t ∧ replay.ready t s

private theorem PeepholeReplay.reachable_prefix {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) {t s : State World}
    (reached : ProgramReachable runtime target t) (pair : PairedPeephole linked runtime s t) :
    BeforePairedStep (step runtime target) replay.reachableReady (instructionCount run.updated.blocks.val) t s := by
  obtain ⟨count, next, bound, path, ready⟩ := replay.prepare pair
  exact ⟨count, next, bound, path, reached.segment path, ready⟩

noncomputable def PeepholeReplay.simulation {linked : LinkedPeephole run coordinates source target external}
    {runtime : Runtime World} (replay : PeepholeReplay linked runtime) :
    StutteringSimulation (step runtime target) (step runtime source) := by
  refine simulateWithTargetPrefixes replay.reachableReady (instructionCount run.updated.blocks.val) ?_ ?_ ?_
  · intro t s t' trace ready after
    obtain ⟨count, earlier, s', positive, segment, pair, same⟩ := replay.continuing ready.2 after
    exact ⟨count, earlier, s', positive, segment, replay.reachable_prefix (.next ready.1 after) pair, same⟩
  · intro t s trace final ready done
    exact replay.finished ready.2 done
  · intro t s t' trace ready after
    exact (Licm.reference_step_unblocked linked.targetTranslation ready.1 after).elim

/-- Package the replay for the exact linked production result. -/
theorem LinkedPeephole.soundUnder
    (linked : LinkedPeephole run coordinates source target external) {runtime : Runtime World}
    (replay : PeepholeReplay linked runtime) : ProgramPipelineSound runtime source target := by
  refine linkedProgramSoundUnder coordinates.layout linked.targetTranslation linked.reference_tables replay.simulation ?_
  intro call process t s valid after before
  have signatures : funSignatures target.funs = funSignatures source.funs := by
    rw [linked.reference_tables.2.1]
    exact coordinates.layout.closure_signatures _
  have validTarget : call.ValidFor target := by
    simpa only [ExportedCall.ValidFor, signatures] using valid
  change BeforePairedStep (step runtime target) replay.reachableReady (instructionCount run.updated.blocks.val)
    (State.initial t process call.args) (State.initial s process call.args)
  exact replay.reachable_prefix (.entry call process t validTarget after)
    (linked.exported_initial_pair replay.verified replay.codeFit replay.tableFit replay.tableWithin
      call process valid before after)

theorem production_peephole_program_pass
    {contract : ProgramPassContract}
    (executed : opt.fold.peephole input fi initial = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ (run : PeepholeExecution input output fi initial final) (coordinates : PeepholeCoordinates run),
      ∃ target, CoreToFullSsa.program output (coordinates.layout.exports external) = some target)
    (replay : ∀ (run : PeepholeExecution input output fi initial final)
      (coordinates : PeepholeCoordinates run) (target : Program)
      (linked : LinkedPeephole run coordinates source target external) {W : Type} (runtime : Runtime W),
      contract runtime → PeepholeReplay linked runtime) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPassUnder contract),
      ReferenceExternalEntries output exports ∧ CoreToFullSsa.program output exports = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := peephole_execution executed
  obtain ⟨coordinates⟩ := run.coordinates
  obtain ⟨target, after⟩ := lowered run coordinates
  obtain ⟨linked⟩ := linked_peephole coordinates before after entries declarations
  have sound {W : Type} (runtime : Runtime W) (valid : contract runtime) :
      ProgramPipelineSound runtime source target :=
    linked.soundUnder (replay run coordinates target linked runtime valid)
  exact ⟨coordinates.layout.exports external, target, ProgramPassUnder.forProgram sound,
    linked.external_relocation, after, ProgramPassUnder.forProgram_apply sound⟩

end BeamcProofs.Opt.FullPassSound.Fold
