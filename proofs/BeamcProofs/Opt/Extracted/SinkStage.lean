import BeamcProofs.Opt.Extracted.SinkTransport
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
/-
  The verified `sink_boxes` stage.

  A sink site matches every continuing step of the second run by a segment
  of the first run. The segment is empty only at an inserted box, where the
  prefix rank of the second run drops (`SinkSite.progress`). So each sweep
  is a program stage for finite and infinite traces (`sweep_sound`), the
  sweeps compose along the actual history (`Sweeps.pipeline`), and the
  production `sink_boxes` run is a stage without callbacks, given
  `BoxReadable` on the original function (`ProductionOptStage.ofSinkVerified`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents Segment)

variable {World : Type} {rel : Point → Point → Prop} {live : Point → Nat → Prop}

/-- **A sink site progresses.** A continuing step of the second run is
matched by a segment of the first run with the same erased trace into a
related pair; an empty segment lowers the rank of the second run. -/
theorem SinkSite.progress {rank : State World → Nat} {runtime : Runtime World} {source target : Program}
    {inv : State World → Prop}
    (invNext : ∀ {s s' : State World} {trace : Trace}, inv s → FullSsa.step runtime source s = .next trace s' → inv s')
    {s t : State World} (site : SinkSite rel live rank runtime source target s t) (holds : inv s)
    {output : Trace} {t' : State World} (stepT : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s', Segment (FullSsa.step runtime source) s n trace s' ∧ Paired rel live inv s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧ (n = 0 → rank t' < rank t) := by
  revert holds stepT
  induction site with
  | @lock s t lock =>
    intro holds stepT
    rw [stepT] at lock
    generalize sourceStep : FullSsa.step runtime source s = left at lock
    cases left with
    | next a s' =>
      simp only [LockStep] at lock
      exact ⟨1, a, s', by simpa using Segment.cons sourceStep (.nil s'), ⟨lock.2, invNext holds sourceStep⟩,
        lock.1, by omega⟩
    | done => simp [LockStep] at lock
    | blocked => simp [LockStep] at lock
    | stuck => simp [LockStep] at lock
  | @removed s s' t silent _ _ ih =>
    intro holds stepT
    obtain ⟨n, trace, s'', seg, paired, events, _⟩ := ih (invNext holds silent) stepT
    exact ⟨n + 1, [] ++ trace, s'', .cons silent seg, paired, by simpa using events, by omega⟩
  | @inserted s t t₀ silent related drop =>
    intro holds stepT
    rw [stepT] at silent
    cases silent
    exact ⟨0, [], s, .nil s, ⟨related, holds⟩, rfl, fun _ => drop⟩

end BeamcProofs.Opt.Extracted.SinkLock

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

section Stage

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}
  (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
  {external : Exports} {source target : Program}
  (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
  (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target)
  (entries : ReferenceExternalEntries core external)
  (codeS : ReferenceFunctionCode source g (sweepReplacement sourceAt sweep).referenceBase)
  (codeT : ReferenceFunctionCode target g' (sweepReplacement sourceAt sweep).referenceBase)
  (resolveS : codeS.resolve = fun _ => none) (resolveT : codeT.resolve = fun _ => none)
  (linkS : codeS.link = CoreToFullSsa.programLink (funIndex := none) core)
  (linkT : codeT.link = CoreToFullSsa.programLink (funIndex := none) (sweptProgram core fi g'))
  (bound : g.blocks.val.length < 2 ^ 32) (unique : UniqueDefs g) (inScope : Scoped g)

set_option quotPrecheck false in
local notation "β" => (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Rel" => SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Live" => SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val

include lowered after entries resolveS resolveT linkS linkT bound unique inScope in
/-- **A sweep is a stage.** Given `BoxReadable` on its input, a sweep
refines finite and infinite traces of every exported call; preemption comes
from the reference lowering of its output. -/
theorem sweep_sound (runtime : Runtime World)
    (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link) :
    ProgramPipelineSound runtime source target := by
  have zero : ∃ blk, g.blocks.val[0]? = some blk := by
    have head := codeS.entryRead
    rw [List.head?_eq_getElem?] at head
    exact ⟨_, head⟩
  have tables := sweep_tables sourceAt sweep zero entries lowered after
  have atoms : target.atomTable = source.atomTable := by
    have identity : PcLayout.exports (fun _ => id) external = external := by
      funext m n a
      unfold PcLayout.exports
      cases external m n a <;> rfl
    exact ((sweepReplacement sourceAt sweep).reference_tables (sweep_relocates sourceAt sweep)
      (sweep_closures sourceAt sweep lowered) lowered (by rw [identity]; exact after)).2.2
  refine ⟨fun call => ?_, by rw [tables.funs], atoms, ?_, ?_, fun _ _ => ⟨preemption_of_core_lowering after runtime⟩⟩
  · unfold ExportedCall.entry
    rw [tables.exports]
  · intro _ call process t s valid targetEntry sourceEntry
    exact sweep_refines sourceAt sweep lowered after entries codeS codeT resolveS resolveT linkS linkT bound unique
      inScope runtime readable call process valid sourceEntry targetEntry
  · intro _ call process t s valid targetEntry sourceEntry
    have samePoint : t = s := by
      unfold ExportedCall.entry at sourceEntry targetEntry
      rw [tables.exports] at targetEntry
      exact Option.some.inj (targetEntry.symm.trans sourceEntry)
    subst samePoint
    have entryRel : Rel t t := by
      have entry := sourceEntry
      unfold ExportedCall.entry at entry
      split at entry
      · split at entry
        · rename_i pc found
          cases Option.some.inj entry
          exact tables.exportsFixed _ _ _ _ found
        · cases entry
      · cases entry
    refine infinite_refines_of_paired_stutter
      (related := SinkLock.Paired Rel Live (ProgramReachable runtime source))
      (rank := fun t _ => prefixRank sweep β t)
      ⟨⟨⟨entryRel, rfl, fun _ _ => rfl, rfl, rfl⟩, .nil, rfl, rfl, fun c member => by
        simp [State.initial] at member⟩, .entry call process t valid sourceEntry⟩ ?_
    intro s t _ paired output t' stepT
    exact (sweep_cover sourceAt sweep lowered after entries codeS codeT resolveS resolveT linkS linkT bound unique
      inScope runtime readable paired.1 paired.2).progress (fun reached step => .next reached step) paired.2 stepT

end Stage

section History

variable {input : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}

/-- **The sink history is a stage.** Every program along the actual history
of sweeps lowers and, given `BoxReadable` on the original function, refines
the original as a program stage. -/
theorem Sweeps.pipeline (sourceAt : input.functions.val[fi.val]? = some f) {external : Exports}
    {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {g : ssa.SsaFunction} {count : U32} (history : Sweeps f g count) :
    ∃ current, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi g) external = some current ∧
      ∀ {World : Type} (runtime : Runtime World),
        BoxReadable runtime source f (historyBase sourceAt) (entryParams f) (CoreToFullSsa.programLink (funIndex := none) input) →
        ProgramPipelineSound runtime source current := by
  obtain ⟨_, code, _, _⟩ := linked_reference_function lowered (List.mem_of_getElem? sourceAt)
  have startBound := accepted.blocks
  have startScoped := verified_scoped code accepted fits edgesFit
  have startUnique := verified_unique_destinations accepted fits
  induction history with
  | initial =>
    rw [swept_self sourceAt]
    exact ⟨source, lowered, fun runtime _ => .refl runtime source⟩
  | @next before after _ _ _ past sweep _ ih =>
    obtain ⟨current, loweredB, soundB⟩ := ih
    obtain ⟨current', loweredB', _, _, transport⟩ := past.sound sourceAt lowered entries accepted fits edgesFit
    cases Option.some.inj (loweredB.symm.trans loweredB')
    have entriesB := (past.lowered sourceAt lowered entries).2
    have at_ := swept_at sourceAt before
    obtain ⟨next, loweredA⟩ := sweep_program_lowering at_ sweep loweredB
    rw [swept_twice] at loweredA
    have loweredA' : CoreToFullSsa.program (funIndex := none) (sweptProgram (sweptProgram input fi before) fi after) external =
        some next := by
      rw [swept_twice]; exact loweredA
    let run := sweepReplacement at_ sweep
    obtain ⟨codeS, resolveS, linkS⟩ := linked_reference_function_at loweredB (List.mem_of_getElem? at_)
      run.selected_locations.1
    obtain ⟨codeT, resolveT, linkT⟩ := linked_reference_function_at loweredA' (List.mem_of_getElem? (swept_at at_ after))
      run.selected_locations.2
    obtain ⟨bound, inScope⟩ := past.scoped startBound startScoped
    have unique := past.uniqueDefs startUnique
    have baseEq : run.referenceBase = historyBase sourceAt := sweep_base sourceAt at_ sweep past.mod_atom_eq
    refine ⟨next, loweredA, fun runtime readable => ?_⟩
    have readableB : BoxReadable runtime current before run.referenceBase codeS.entry.params.val codeS.link := by
      have known := (transport runtime readable).1
      rw [← baseEq, ← past.entry_params, ← code_entry_params codeS, ← linkS] at known
      exact known
    exact (soundB runtime readable).trans (sweep_sound at_ sweep loweredB loweredA' entriesB codeS codeT resolveS
      resolveT linkS linkT bound unique inScope runtime readableB)

end History

end BeamcProofs.Opt.Extracted.SinkLayout

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceExternalEntries instructionCount)

/-- **The verified `sink_boxes` stage.** Replacing a verified function of a
lowered program by its `sink_boxes` output is a production stage, with no
callback: the only source-semantic premise is `BoxReadable` on the original
function (plan A). -/
theorem ProductionOptStage.ofSinkVerified {contract : ProgramPassContract} {p q : ssa.SsaProgram}
    {fi : Usize} {f output : ssa.SsaFunction} {moves : U32} {external : Exports} {source target : Program}
    (run : opt.sink.sink_boxes f = ok (moves, output))
    (sourceAt : p.functions.val[fi.val]? = some f)
    (replace : q = { p with functions := p.functions.set fi output })
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (entries : ReferenceExternalEntries p external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (readable : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      SinkLayout.BoxReadable runtime source f (SinkLayout.historyBase sourceAt) (SinkLayout.entryParams f)
        (CoreToFullSsa.programLink (funIndex := none) p)) :
    ProductionOptStage contract source target := by
  subst replace
  obtain ⟨current, lowered, sound⟩ :=
    (SinkLayout.sweeps run).pipeline sourceAt before entries accepted fits edgesFit
  cases Option.some.inj (lowered.symm.trans after)
  exact ⟨fun runtime valid => sound runtime (readable runtime valid)⟩

end BeamcProofs.Opt.FullPassSound
