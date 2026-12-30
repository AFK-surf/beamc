import BeamcProofs.Opt.Extracted.SroaInstallShape
/-
  Lockstep of installing a wrapper, outside the wrapper's own steps.

  From related states whose source frame is outside the original, the
  target runs the source block relocated by the install layout; its
  successors stay in the same unchanged function, where the layout is a
  translation, and its calls enter related entries
  (`AppliedOne.outside_lock`). From related states whose source frame is in
  the original, away from its entry prologue and its converted returns, the
  target runs the same block of the installed worker
  (`AppliedOne.body_lock`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (Related LockStep BlockLanding Resumes FrameRel callTarget edges callMode)

variable {World : Type} {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

theorem AppliedOne.inWrap_outside {sp tp : Point} (outside : ¬ out.InOriginal sp) : out.inWrap sp tp = false := by
  simp only [AppliedOne.inWrap, decide_eq_false_iff_not, not_and]
  exact fun inside => absurd inside outside

section Lock

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target)
include lowS lowT

/-- **Outside the original, the source block and its relocation step in
lockstep.** -/
theorem AppliedOne.outside_lock (consistent : CaptureConsistent p)
    (entries : ReferenceExternalEntries out.appendedProgram external) (runtime : Runtime World) {s t : State World}
    (related : Related out.rel out.inWrap out.Wrapper s t) (outside : ¬ out.InOriginal s.frame.point)
    (moved : t.frame.point.pc = out.layout s.frame.point.modAtom s.frame.point.pc) :
    LockStep out.rel out.inWrap out.Wrapper (step runtime source s) (step runtime target t) := by
  obtain ⟨exportsRel, funsRel, _, _⟩ := out.install_tables lowS lowT consistent entries
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  have hereFlat := out.inWrap_outside (tp := t.frame.point) outside
  rcases out.outside_block lowS lowT consistent (m := s.frame.point.modAtom) (pc := s.frame.point.pc) outside with
    ⟨_, noneT⟩ | ⟨g, b, code, block, placed, other, gMod, link, resolve, low, high, readS, located, readT⟩
  · have stuckT : step runtime target t = .stuck := by
      unfold FullSsa.step
      simp only [State.currentModule, sameModule, moved, noneT]
    rw [stuckT]
    exact SroaLock.LockStep.stuck _
  · have stepS : step runtime source s = exec runtime source s block := by
      unfold FullSsa.step
      simp only [State.currentModule, readS]
    have stepT : step runtime target t =
        exec runtime target t (rewriteBlock (out.layout s.frame.point.modAtom) id block) := by
      unfold FullSsa.step
      simp only [State.currentModule, sameModule, moved, readT]
    rw [stepS, stepT]
    have shape := reference_code_shape lowS readS
    refine related.block runtime exportsRel funsRel (SroaLock.moved_rewrite _ shape) ?_
    have size := CoreToFullSsa.function_size_eq_blockPc0 code.lowered
    have hw : width g = blockPc g 0 g.blocks.val.length := rfl
    have inside : b ≤ s.frame.point.pc ∧ s.frame.point.pc < b + code.compiled.size := ⟨low, by omega⟩
    have readG : (source.blocks g.mod_atom.val)[s.frame.point.pc]? = some block := by rw [gMod]; exact readS
    have inG (x : Nat) (lo : b ≤ x) (hi : x < b + code.compiled.size) :
        ¬ out.InOriginal ⟨s.frame.point.modAtom, x⟩ ∧
          out.layout s.frame.point.modAtom x = out.layout s.frame.point.modAtom b + (x - b) := by
      have interval := out.placed_interval placed other lo (by omega)
      exact ⟨interval.1 (by omega), interval.2⟩
    have pcG := inG _ inside.1 inside.2
    have relG (x : Nat) (lo : b ≤ x) (hi : x < b + code.compiled.size) :
        out.rel ⟨s.frame.point.modAtom, x⟩ ⟨s.frame.point.modAtom, out.layout s.frame.point.modAtom x⟩ ∧
          out.inWrap ⟨s.frame.point.modAtom, x⟩ ⟨s.frame.point.modAtom, out.layout s.frame.point.modAtom x⟩ = false ∧
          (out.layout s.frame.point.modAtom x ≤ t.frame.point.pc ↔ x ≤ s.frame.point.pc) := by
      have xG := inG x lo hi
      refine ⟨⟨rfl, .inl ⟨xG.1, rfl⟩⟩, out.inWrap_outside xG.1, ?_⟩
      rw [moved, xG.2, pcG.2]
      omega
    refine ⟨fun resuming => ?_, fun body fb isPrim failure => ?_, fun term x isControl target => ?_,
      fun term isControl e member => ?_, fun _ _ _ => hereFlat⟩
    · obtain ⟨writes, member⟩ := next_successor resuming
      have range := successor_inside code inside readG member
      have rg := relG _ range.1 range.2
      have nextEq : t.frame.point.pc + 1 = out.layout s.frame.point.modAtom (s.frame.point.pc + 1) := by
        rw [moved, (inG _ range.1 range.2).2, pcG.2]
        omega
      refine ⟨⟨?_, ?_, related.frame.regs, related.frame.handlers, related.frame.targetHandlers⟩, ?_⟩
      · simp only [State.advance, State.atPc]
        rw [sameModule, nextEq]
        exact rg.1
      · simp only [State.advance, State.atPc]
        exact sameModule
      · simp only [State.advance, State.atPc]
        rw [sameModule, nextEq, rg.2.1, hereFlat]
    · subst isPrim
      have range := successor_inside code inside readG (exit_successor (pc := s.frame.point.pc) failure)
      have rg := relG _ range.1 range.2
      exact ⟨rg.1, rg.2.1.trans hereFlat.symm, rg.2.2⟩
    · subst isControl
      have entry := located.direct_entry link resolve
      cases term
      all_goals simp only [callTarget, reduceCtorEq, Option.some.injEq] at target
      all_goals subst target
      all_goals simp only [DirectEntry] at entry
      all_goals obtain ⟨h, placedH⟩ := entry
      all_goals rw [gMod] at placedH
      all_goals exact out.entry_rel placedH
    · subst isControl
      obtain ⟨writes, edge⟩ := edge_successor (pc := s.frame.point.pc) member
      have range := successor_inside code inside readG edge
      have rg := relG _ range.1 range.2
      exact ⟨rg.1, rg.2.1.trans hereFlat.symm, rg.2.2⟩

/-- Moving an original PC into the installed worker. -/
abbrev AppliedOne.shift (pc : Nat) : Nat := out.workerBase + (pc - out.base)

/-- **In the original, away from its converted returns, the original's block
and the installed worker's step in lockstep.** -/
theorem AppliedOne.body_lock (consistent : CaptureConsistent p)
    (entries : ReferenceExternalEntries out.appendedProgram external) (runtime : Runtime World) {s t : State World}
    (related : Related out.rel out.inWrap out.Wrapper s t) (inside : out.InOriginal s.frame.point)
    (moved : t.frame.point.pc = out.workerTarget + (s.frame.point.pc - out.base))
    (notReturn : ∀ row blk values, out.original.blocks.val[row]? = some blk → blk.term = .Return values →
      s.frame.point.pc ≠ blockPc out.original out.base row + blk.instrs.val.length) :
    LockStep out.rel out.inWrap out.Wrapper (step runtime source s) (step runtime target t) := by
  obtain ⟨exportsRel, funsRel, _, _⟩ := out.install_tables lowS lowT consistent entries
  have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
  obtain ⟨inModule, low, high⟩ := inside
  have placed : (out.original, out.base) ∈ moduleLayout out.appendedProgram out.original.mod_atom.val :=
    out.replacement.selected_locations.1
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at lowS
    (List.mem_of_getElem? out.original_at_appended) placed
  have size := CoreToFullSsa.function_size_eq_blockPc0 code.lowered
  have widthEq := out.original_width
  have hw : width out.original = blockPc out.original 0 out.original.blocks.val.length := rfl
  have range : out.base ≤ s.frame.point.pc ∧ s.frame.point.pc < out.base + code.compiled.size := ⟨low, by omega⟩
  obtain ⟨block, readS, located⟩ := code.instruction_location range
  have readM : (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some block := by
    rw [inModule]; exact readS
  have stepS : step runtime source s = exec runtime source s block := by
    unfold FullSsa.step
    simp only [State.currentModule, readM]
  have wrapped (x : Nat) (lo : out.base ≤ x) (hi : x < out.originalEnd) :
      out.rel ⟨s.frame.point.modAtom, x⟩ ⟨s.frame.point.modAtom, out.workerTarget + (x - out.base)⟩ ∧
        out.inWrap ⟨s.frame.point.modAtom, x⟩ ⟨s.frame.point.modAtom, out.workerTarget + (x - out.base)⟩ = true ∧
        (out.workerTarget + (x - out.base) ≤ t.frame.point.pc ↔ x ≤ s.frame.point.pc) := by
    have inX : out.InOriginal ⟨s.frame.point.modAtom, x⟩ := ⟨inModule, lo, hi⟩
    refine ⟨⟨rfl, .inr (.inl ⟨inX, rfl⟩)⟩, ?_, by rw [moved]; omega⟩
    simp only [AppliedOne.inWrap, decide_eq_true_eq]
    exact ⟨inX, inModule, Nat.le_add_right _ _, by simp only [AppliedOne.span]; omega⟩
  have tp : t.frame.point = ⟨s.frame.point.modAtom, out.workerTarget + (s.frame.point.pc - out.base)⟩ := by
    rw [← sameModule, ← moved]
  have hereFlat : out.inWrap s.frame.point t.frame.point = true := by
    rw [tp]
    exact (wrapped _ low high).2.1
  have resumesAt (resumable : ∃ writes, (s.frame.point.pc + 1, writes) ∈ referenceSuccessors s.frame.point.pc block) :
      Resumes out.rel out.inWrap s t := by
    obtain ⟨writes, member⟩ := resumable
    have next := successor_inside code range readS member
    have rg := wrapped (s.frame.point.pc + 1) next.1 (by omega)
    have nextEq : t.frame.point.pc + 1 = out.workerTarget + (s.frame.point.pc + 1 - out.base) := by
      rw [moved]; omega
    refine ⟨⟨?_, ?_, related.frame.regs, related.frame.handlers, related.frame.targetHandlers⟩, ?_⟩
    · simp only [State.advance, State.atPc]
      rw [sameModule, nextEq]
      exact rg.1
    · simp only [State.advance, State.atPc]
      exact sameModule
    · simp only [State.advance, State.atPc]
      rw [sameModule, nextEq, rg.2.1, hereFlat]
  have directEntry := located.direct_entry link resolve
  cases located with
  | instruction row col blk ins actual rowAt colAt position lowered =>
    have readT := out.body_instr lowS lowT consistent code link rowAt colAt lowered
    rw [← position, ← moved] at readT
    have stepT : step runtime target t = exec runtime target t
        (rewriteBlock (out.layout out.module) id
          (rewriteInstructionExits (fun pc => pc) (fun pc => out.workerBase + (pc - out.base)) block)) := by
      unfold FullSsa.step
      simp only [State.currentModule, sameModule, inModule, readT]
    rw [stepS, stepT]
    have shape := reference_code_shape lowS readM
    rw [link] at lowered
    cases block with
    | prim body =>
      have form : rewriteBlock (out.layout out.module) id
          (rewriteInstructionExits (fun pc => pc) (fun pc => out.workerBase + (pc - out.base)) (.prim body)) =
          .prim { body with
            failBlock := body.failBlock.map (fun pc => out.layout out.module (out.workerBase + (pc - out.base))) } := by
        cases body
        simp [rewriteInstructionExits, rewriteBlock, Option.map_map, Function.comp_def]
      rw [form]
      refine related.block runtime exportsRel funsRel (callPc := id) (edgePc := id) rfl
        ⟨fun _ => resumesAt (next_successor (.inl ⟨body, rfl⟩)), fun body' fb isPrim failure => ?_,
          (fun _ _ isControl => by cases isControl), (fun _ isControl => by cases isControl),
          (fun _ isControl => by cases isControl)⟩
      cases isPrim
      have next := successor_inside code range readS (exit_successor (pc := s.frame.point.pc) failure)
      have rg := wrapped fb next.1 (by omega)
      have shifted := out.worker_layout (pc := fb) next.1
      simp only [AppliedOne.toWorker] at shifted
      simp only [State.currentModule]
      rw [shifted]
      exact ⟨rg.1, rg.2.1.trans hereFlat.symm, rg.2.2⟩
    | ext body => exact absurd shape (by simp [ReferenceBlock])
    | control term =>
      have controlShape := instruction_control lowered
      have form : rewriteBlock (out.layout out.module) id
          (rewriteInstructionExits (fun pc => pc) (fun pc => out.workerBase + (pc - out.base)) (.control term)) =
          rewriteBlock (out.layout out.module ∘ fun pc => pc) id (.control term) := by
        show rewriteBlock _ id (rewriteBlock (fun pc => pc) id (.control term)) = _
        rw [rewriteBlock_comp, Function.comp_id]
      rw [form]
      refine related.block runtime exportsRel funsRel (SroaLock.moved_rewrite _ shape)
        ⟨fun resuming => resumesAt (next_successor resuming), (fun _ _ isPrim => by cases isPrim),
          fun term' x isControl target => ?_, fun term' isControl e member => ?_,
          fun term' isControl ends => ?_⟩
      · cases isControl
        have entry := directEntry
        cases term
        all_goals simp only [callTarget, reduceCtorEq, Option.some.injEq] at target
        all_goals subst target
        all_goals simp only [DirectEntry] at entry
        all_goals obtain ⟨h, placedH⟩ := entry
        all_goals simp only [State.currentModule]
        all_goals rw [inModule]
        all_goals exact out.entry_rel placedH
      · cases isControl
        rw [controlShape.1] at member
        cases member
      · cases isControl
        exfalso
        rcases ends with ⟨operand, isRet⟩ | ⟨operands, isRet⟩ | isTail
        · exact controlShape.2.1 operand isRet
        · exact controlShape.2.2.1 operands isRet
        · exact controlShape.2.2.2 isTail
  | terminator row blk term rowAt position lowered =>
    have shape := reference_code_shape lowS readM
    have retained : opt.sroa.return_value blk.term = ok (true, none) := by
      rcases out.candidate.terminators blk (List.mem_of_getElem? rowAt) with other | ⟨found, _⟩
      · exact other
      · obtain ⟨_, values, isReturn, _⟩ := return_value_sound found
        exact absurd position (notReturn row blk values rowAt isReturn)
    rw [link, resolve] at lowered
    have readT := out.body_term lowS lowT consistent code link resolve rowAt retained (by rw [link, resolve]; exact lowered)
    rw [← position, ← moved] at readT
    have stepT : step runtime target t = exec runtime target t
        (rewriteBlock (out.layout out.module) id
          (rewriteBlock (fun pc => out.workerBase + (pc - out.base)) id (.control term))) := by
      unfold FullSsa.step
      simp only [State.currentModule, sameModule, inModule, readT]
    rw [stepS, stepT, rewriteBlock_comp, Function.comp_id]
    have movedTerm := SroaLock.moved_rewrite (out.layout out.module ∘ fun pc => out.workerBase + (pc - out.base))
      shape
    rcases retained_terminator retained lowered with isRet | ⟨c, yes, no, isCond⟩
    · subst isRet
      have form : rewriteBlock (out.layout out.module ∘ fun pc => out.workerBase + (pc - out.base)) id
          (.control (.ret (.param 0))) = .control (.ret (.param 0)) := rfl
      have stuck : exec runtime target t (.control (.ret (.param 0))) = .stuck := by
        simp [exec, FullSsa.execTerm, Operand.read]
      rw [form, stuck]
      exact SroaLock.LockStep.stuck _
    · subst isCond
      refine related.block runtime exportsRel funsRel movedTerm
        ⟨fun resuming => ?_, (fun _ _ isPrim => by cases isPrim), fun term' x isControl target => ?_,
          fun term' isControl e member => ?_, fun term' isControl ends => ?_⟩
      · exfalso
        rcases resuming with ⟨_, isPrim⟩ | ⟨term', isControl, ⟨mode, called, _⟩ | ⟨cost, isCheck⟩⟩
        · cases isPrim
        · cases isControl
          simp [callMode] at called
        · cases isControl
          cases isCheck
      · cases isControl
        simp [callTarget] at target
      · cases isControl
        obtain ⟨writes, edge⟩ := edge_successor (pc := s.frame.point.pc) member
        have next := successor_inside code range readS edge
        have rg := wrapped e.target next.1 (by omega)
        have shifted := out.worker_layout (pc := e.target) next.1
        simp only [AppliedOne.toWorker] at shifted
        simp only [State.currentModule, Function.comp]
        rw [shifted]
        exact ⟨rg.1, rg.2.1.trans hereFlat.symm, rg.2.2⟩
      · cases isControl
        exfalso
        rcases ends with ⟨_, isRet⟩ | ⟨_, isRet⟩ | isTail
        · cases isRet
        · cases isRet
        · simp [callMode] at isTail

end Lock

/-- **Along the production `sroa` pass, installing each wrapper runs in
lockstep away from the wrapper's own steps.** Each plan step leaves the
program unchanged or is an application whose program with the wrapper
installed, lowered with the moved exports, steps in lockstep with the
program with the worker appended: outside the original with the moved code,
inside it, away from converted returns, with the installed worker. -/
theorem sroa_install_lockstep {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {s s' : ssa.SsaProgram}, PlanStep plans callers i s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          ∀ {external : Exports} {source target : Program},
            CoreToFullSsa.program (funIndex := none) out.appendedProgram external = some source →
            CoreToFullSsa.program (funIndex := none) out.installedProgram (out.layout.exports external) = some target →
            CaptureConsistent s → ReferenceExternalEntries out.appendedProgram external →
            ∀ (runtime : Runtime World) {σ τ : State World}, Related out.rel out.inWrap out.Wrapper σ τ →
              (¬ out.InOriginal σ.frame.point →
                τ.frame.point.pc = out.layout σ.frame.point.modAtom σ.frame.point.pc →
                LockStep out.rel out.inWrap out.Wrapper (step runtime source σ) (step runtime target τ)) ∧
              (out.InOriginal σ.frame.point →
                τ.frame.point.pc = out.workerTarget + (σ.frame.point.pc - out.base) →
                (∀ row blk values, out.original.blocks.val[row]? = some blk → blk.term = .Return values →
                  σ.frame.point.pc ≠ blockPc out.original out.base row + blk.instrs.val.length) →
                LockStep out.rel out.inWrap out.Wrapper (step runtime source σ) (step runtime target τ)) := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro external source target lowS lowT consistent entries runtime σ τ related
    exact ⟨fun outside moved => out.outside_lock lowS lowT consistent entries runtime related outside moved,
      fun inside moved notReturn => out.body_lock lowS lowT consistent entries runtime related inside moved notReturn⟩

end BeamcProofs.Opt.Extracted.Sroa
