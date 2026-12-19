import BeamcProofs.Opt.Extracted.SroaInstallShape
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
/-
  Extending a program's code is a program stage.

  The target keeps the source's tables and, at every PC where the source has
  code, the same block. A source frame relates to the target frame at the
  same point, wherever the source has code (`CodeRel`). Every successor of a
  block, every function entry and every table entry of the source's
  lowering has code, so the two programs step in lockstep (`extend_lock`)
  and the target refines the source (`extend_sound`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (MatchStep Steps)
open BeamcProofs.Opt.Extracted.SroaLock (Related LockStep Stack RegLe MovedBlock MovedTerm BlockLanding)

variable {World : Type}

/-- The same point, where the source has code. -/
def CodeRel (source : Program) (sp tp : Point) : Prop :=
  tp = sp ∧ ∃ block, (source.blocks sp.modAtom)[sp.pc]? = some block

/-- No frame is wrapped. -/
abbrev noWrap : Point → Point → Bool := fun _ _ => false

/-- No wrapper continuation. -/
abbrev noCont : Continuation → Prop := fun _ => False

/-- A block moves to itself. -/
theorem moved_self {block : Block} (shape : ReferenceBlock block) : MovedBlock id id id block block := by
  cases block with
  | prim body => simp [MovedBlock]
  | control term =>
    cases term <;> simp only [ReferenceBlock] at shape
    all_goals simp [MovedBlock, MovedTerm]
  | ext body => exact absurd shape (by simp [ReferenceBlock])

/-- A lockstep matches a target step, and a continuing target step by one
continuing source step. -/
theorem lock_match {rel : Point → Point → Prop} {inWrap : Point → Point → Bool} {wrap : Continuation → Prop}
    {runtime : Runtime World} {source target : Program} {s t : State World}
    (lock : LockStep rel inWrap wrap (step runtime source s) (step runtime target t)) :
    MatchStep (step runtime source) (Related rel inWrap wrap) s (step runtime target t) ∧
      ∀ {output t'}, step runtime target t = .next output t' →
        ∃ trace s', step runtime source s = .next trace s' ∧ Related rel inWrap wrap s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents output := by
  constructor
  · generalize sourceStep : step runtime source s = left at lock
    generalize targetStep : step runtime target t = right at lock
    cases left <;> cases right <;> simp only [SroaLock.LockStep] at lock <;> simp only [MatchStep]
    case next.next a s' b t' =>
      exact ⟨a, s', by simpa using Steps.next sourceStep (.refl s'), lock.1, lock.2⟩
    case done.done a f b g =>
      obtain ⟨events, rfl⟩ := lock
      exact ⟨[], a, s, .refl s, sourceStep, by simpa using events⟩
    case blocked.blocked a s' b t' =>
      exact ⟨[], a, s, s', .refl s, sourceStep, by simpa using lock.1, lock.2⟩
  · intro output t' next
    rw [next] at lock
    generalize sourceStep : step runtime source s = left at lock
    cases left <;> simp only [SroaLock.LockStep] at lock
    case next a s' => exact ⟨a, s', rfl, lock.2, lock.1⟩

section Extend

variable {core : ssa.SsaProgram} {external : Exports} {source target : Program}
  (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
include lowered

/-- A placed function's entry has code. -/
theorem entry_code {point : Point} (entry : ReferenceEntry core point) :
    ∃ block, (source.blocks point.modAtom)[point.pc]? = some block := by
  obtain ⟨h, placed⟩ := entry
  have hModule := SinkLayout.moduleLayout_member placed
  obtain ⟨code, _, _⟩ := linked_reference_function_at lowered hModule.1 (by rw [hModule.2]; exact placed)
  have size := CoreToFullSsa.function_size_eq_blockPc0 code.lowered
  have nonempty : h.blocks.val ≠ [] := by
    intro empty
    have head := code.entryRead
    rw [empty] at head
    cases head
  have positive := blockPc_end_gt 0 nonempty
  obtain ⟨block, read, _⟩ := code.instruction_location (pc := point.pc)
    (show point.pc ≤ point.pc ∧ point.pc < point.pc + code.compiled.size by omega)
  rw [hModule.2] at read
  exact ⟨block, read⟩

/-- **Related tables**: the source's export and closure entries have code. -/
theorem extend_tables (entries : ReferenceExternalEntries core external) (exportsEq : target.exports = source.exports)
    (funsEq : target.funs = source.funs) :
    SroaLock.ExportsRel (CodeRel source) noWrap source.exports target.exports ∧
      SroaLock.FunsRel (CodeRel source) noWrap source.funs target.funs := by
  refine ⟨fun m n a => ⟨fun pc found => ?_, fun found => ?_, fun found => ?_⟩, ⟨fun m i entry found => ?_,
    by rw [funsEq]⟩⟩
  · rw [exportsEq] at found
    exact ⟨pc, found, ⟨rfl, entry_code lowered (linked_reference_function_entry lowered entries found)⟩, rfl⟩
  · rw [exportsEq] at found; exact found
  · rw [exportsEq] at found; exact found
  · rw [funsEq] at found
    exact ⟨entry, found, rfl, ⟨rfl, entry_code lowered (linked_reference_closure_entry lowered found)⟩, rfl⟩

/-- **The source and the extended target step in lockstep.** -/
theorem extend_lock (entries : ReferenceExternalEntries core external)
    (extends_ : ∀ (m pc : Nat) (block : Block), (source.blocks m)[pc]? = some block → (target.blocks m)[pc]? = some block)
    (exportsEq : target.exports = source.exports) (funsEq : target.funs = source.funs)
    (runtime : Runtime World) {s t : State World} (related : Related (CodeRel source) noWrap noCont s t) :
    LockStep (CodeRel source) noWrap noCont (step runtime source s) (step runtime target t) := by
  obtain ⟨exportsRel, funsRel⟩ := extend_tables lowered entries exportsEq funsEq
  obtain ⟨same, block, readS⟩ := related.frame.point
  have readT := extends_ _ _ _ readS
  rw [← same] at readT
  have stepS : step runtime source s = exec runtime source s block := by
    unfold FullSsa.step
    simp only [State.currentModule, readS]
  have stepT : step runtime target t = exec runtime target t block := by
    unfold FullSsa.step
    simp only [State.currentModule, readT]
  rw [stepS, stepT]
  refine related.block runtime exportsRel funsRel (moved_self (reference_code_shape lowered readS)) ?_
  obtain ⟨g, b, code, _, gMod, _, resolve, link, low, compiled⟩ := linked_reference_pc_origin lowered readS
  have inside : b ≤ s.frame.point.pc ∧ s.frame.point.pc < b + code.compiled.size := ⟨low, by
    have := (Array.getElem?_eq_some_iff.mp compiled).1; omega⟩
  have readG : (source.blocks g.mod_atom.val)[s.frame.point.pc]? = some block := by rw [gMod]; exact readS
  obtain ⟨located⟩ : Nonempty (ReferenceInstructionAt code s.frame.point.pc block) := by
    obtain ⟨blockL, readL, located⟩ := code.instruction_location inside
    rw [readG] at readL
    cases readL
    exact ⟨located⟩
  have hasCode (x : Nat) (range : b ≤ x ∧ x < b + code.compiled.size) :
      CodeRel source ⟨s.currentModule, x⟩ ⟨s.currentModule, x⟩ := by
    obtain ⟨blockX, readX, _⟩ := code.instruction_location (pc := x) range
    rw [gMod] at readX
    exact ⟨rfl, blockX, readX⟩
  refine ⟨fun resuming => ?_, fun body fb isPrim failure => ?_, fun term x isControl found => ?_,
    fun term isControl e member => ?_, fun _ _ _ => rfl⟩
  · obtain ⟨writes, member⟩ := next_successor resuming
    have rel := hasCode _ (successor_inside code inside readG member)
    refine ⟨⟨?_, ?_, related.frame.regs, related.frame.handlers, related.frame.targetHandlers⟩, rfl⟩
    · simp only [State.advance, State.atPc]
      rw [same]
      exact ⟨rfl, rel.2⟩
    · simp only [State.advance, State.atPc]
      rw [same]
  · subst isPrim
    exact ⟨hasCode _ (successor_inside code inside readG (exit_successor (pc := s.frame.point.pc) failure)), rfl,
      by rw [same]; rfl⟩
  · subst isControl
    have entry := located.direct_entry link resolve
    cases term
    all_goals simp only [SroaLock.callTarget, reduceCtorEq, Option.some.injEq] at found
    all_goals subst found
    all_goals simp only [DirectEntry] at entry
    all_goals rw [gMod] at entry
    all_goals exact ⟨⟨rfl, entry_code lowered entry⟩, rfl⟩
  · subst isControl
    obtain ⟨writes, edge⟩ := edge_successor (pc := s.frame.point.pc) member
    exact ⟨hasCode _ (successor_inside code inside readG edge), rfl, by rw [same]; rfl⟩

/-- **Extending a program's code is a program stage.** A target that keeps
the source's tables and its code at every PC where the source has code
refines finite and infinite traces of every exported call; preemption comes
from the target's own lowering. -/
theorem extend_sound (entries : ReferenceExternalEntries core external)
    (extends_ : ∀ (m pc : Nat) (block : Block), (source.blocks m)[pc]? = some block → (target.blocks m)[pc]? = some block)
    (exportsEq : target.exports = source.exports) (funsEq : target.funs = source.funs)
    (atoms : target.atomTable = source.atomTable) {core' : ssa.SsaProgram} {external' : Exports}
    (lowT : CoreToFullSsa.program (funIndex := none) core' external' = some target) (runtime : Runtime World) :
    ProgramPipelineSound runtime source target := by
  have lock := fun {s t : State World} (related : Related (CodeRel source) noWrap noCont s t) =>
    lock_match (extend_lock lowered entries extends_ exportsEq funsEq runtime related)
  have start : ∀ (call : ExportedCall) (process : Process World) {t s : Point},
      call.entry target = some t → call.entry source = some s →
      Related (CodeRel source) noWrap noCont (State.initial s process call.args) (State.initial t process call.args) := by
    intro call process t s targetEntry sourceEntry
    have same : t = s := by
      unfold ExportedCall.entry at targetEntry sourceEntry
      rw [exportsEq] at targetEntry
      exact Option.some.inj (targetEntry.symm.trans sourceEntry)
    subst same
    have code : ∃ block, (source.blocks t.modAtom)[t.pc]? = some block := by
      unfold ExportedCall.entry at sourceEntry
      split at sourceEntry
      · split at sourceEntry
        · rename_i pc found
          cases Option.some.inj sourceEntry
          exact entry_code lowered (linked_reference_function_entry lowered entries found)
        · cases sourceEntry
      · cases sourceEntry
    exact ⟨⟨⟨rfl, code⟩, rfl, RegLe.refl _, rfl, rfl⟩, .nil, rfl, fun c member => by simp [State.initial] at member,
      fun c member => by simp [State.initial] at member⟩
  refine ⟨fun call => ?_, by rw [funsEq], atoms, ?_, ?_, fun _ _ => ⟨preemption_of_core_lowering lowT runtime⟩⟩
  · unfold ExportedCall.entry
    rw [exportsEq]
  · intro _ call process t s _ targetEntry sourceEntry
    exact ProgramSimulation.observable_trace_refines_paired runtime source target
      (Related (CodeRel source) noWrap noCont) _ _ (start call process targetEntry sourceEntry)
      fun s t _ related => (lock related).1
  · intro _ call process t s _ targetEntry sourceEntry
    refine infinite_refines_of_paired_stutter (related := Related (CodeRel source) noWrap noCont)
      (rank := fun _ _ => 0) (start call process targetEntry sourceEntry) ?_
    intro s t _ related output t' stepT
    obtain ⟨trace, s', stepS, related', events⟩ := (lock related).2 stepT
    exact ⟨1, trace ++ [], s', .cons stepS (.nil s'), related', by simpa using events, fun one => by omega⟩

end Extend

end BeamcProofs.Opt.Extracted.Sroa
