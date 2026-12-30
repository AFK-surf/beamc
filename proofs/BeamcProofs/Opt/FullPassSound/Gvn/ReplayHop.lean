/-
# Linked reference edits are resumable hops

A pass proved through `LinkedReference` and `ReferenceReplay` (GVN, DCE, Fold, parameter
forwarding, the absorbed part of `merge_blocks`) already builds a stuttering simulation
(`LinkedReference.simulationOfReplay`) whose relation carries `ProgramReachable`, so it holds after
a `.blocked` step as well as after a `.next` one. `ReplayCertified` keeps that simulation instead
of collapsing it into `ProgramPipelineSound`; `ReplayCertified.hop` hands it over as a `SafeHop`
from every valid exported call. The stuck case is free: a replayed source step is matched with
`MatchedMachineResult`, whose only result paired with a stuck target step is a stuck source step.
-/
import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPassUnder
import BeamcProofs.Refine.Resumable
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

variable {World : Type} {input optimized : ssa.SsaProgram} {index : Usize}
  {edit : FunctionEdit input optimized index} {source target : Program}

/-- From a related pair, a stuck target is matched by a stuck source after a silent prefix. -/
theorem LinkedReference.stuck_matches (linked : LinkedReference edit source target)
    {runtime : Runtime World} (replay : ReferenceReplay linked runtime) {compared before : State World}
    (related : RelatedExecution linked runtime before compared)
    (stuck : step runtime target compared = .stuck) :
    ∃ n trace s', Segment (Top.resumeStep (step runtime source)) before n trace s' ∧
      step runtime source s' = .stuck := by
  obtain ⟨steps, ready, path, _, matched⟩ := replay related
  rw [stuck] at matched
  generalize sourceStep : step runtime source ready = result at matched
  cases matched
  exact ⟨steps, [], ready, path.resume, sourceStep⟩

/-- The resumable hop of a linked reference edit from the entry states of a valid exported call. -/
noncomputable def LinkedReference.resumableHop (linked : LinkedReference edit source target)
    {runtime : Runtime World} (replay : ReferenceReplay linked runtime)
    (call : ExportedCall) (process : Process World) {original optimizedPoint : Point}
    (valid : call.ValidFor source) (originalEntry : call.entry source = some original)
    (optimizedEntry : call.entry target = some optimizedPoint) :
    Top.ResumableHop (step runtime target) (step runtime source)
      (State.initial optimizedPoint process call.args) (State.initial original process call.args) :=
  Top.ResumableHop.ofStuttering (linked.simulationOfReplay replay)
    (by
      simpa only [LinkedReference.simulationOfReplay] using
        linked.initial (runtime := runtime) call process valid originalEntry optimizedEntry)
    (fun related stuck => linked.stuck_matches replay related stuck)

/-- A whole-program certificate of a linked reference edit, keeping its replay (hence its state
relation) instead of only its consequences from the entry states. -/
def ReplayCertified (runtime : Runtime World) (source target : Program) : Prop :=
  ∃ (input optimized : ssa.SsaProgram) (index : Usize) (edit : FunctionEdit input optimized index)
    (linked : LinkedReference edit source target), ReferenceReplay linked runtime

theorem ReplayCertified.of (linked : LinkedReference edit source target) {runtime : Runtime World}
    (replay : ReferenceReplay linked runtime) : ReplayCertified runtime source target :=
  ⟨input, optimized, index, edit, linked, replay⟩

theorem ReplayCertified.sound {runtime : Runtime World} (certified : ReplayCertified runtime source target) :
    ProgramPipelineSound runtime source target := by
  obtain ⟨_, _, _, _, linked, replay⟩ := certified
  exact linked.soundUnder replay

/-- The certificate's simulation, from the entry states of every valid exported call. -/
theorem ReplayCertified.hop {runtime : Runtime World} (certified : ReplayCertified runtime source target)
    (call : ExportedCall) (process : Process World) {t s : Point} (valid : call.ValidFor source)
    (ht : call.entry target = some t) (hs : call.entry source = some s) :
    Top.SafeHop (step runtime target) (step runtime source)
      (State.initial t process call.args) (State.initial s process call.args) := by
  obtain ⟨_, _, _, _, linked, replay⟩ := certified
  exact fun _ => ⟨linked.resumableHop replay call process valid hs ht⟩

/-- A stage certified by linked reference edits under its contract is resumable. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStageR.ofReplay {contract : ProgramPassContract}
    (certified : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      ReplayCertified runtime source target) :
    ProductionOptStageR contract source target :=
  ⟨⟨fun runtime valid => (certified runtime valid).sound⟩,
    fun {_} runtime valid _ call process {_ _} validCall ht hs =>
      (certified runtime valid).hop call process validCall ht hs⟩

end BeamcProofs.Opt.FullPassSound.Gvn
