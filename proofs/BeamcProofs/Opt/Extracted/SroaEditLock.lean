import BeamcProofs.Opt.Extracted.SroaEditFlag
/-
  Outside the edited caller, the two programs step in lockstep.

  Export and closure entries of the source are related to their moved
  entries, with their arguments in the view (`CallEdit.edit_tables`). At a
  source PC with code outside the caller, the source block and its moved
  copy step in lockstep from related states, unless the block returns or
  tail calls into an edited caller (`CallEdit.outside_lock`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode callTarget edges)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack Resumes BlockLanding)

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

/-- **Related tables**: export and closure entries of the source are related
to their moved entries, with their arguments in the view. -/
theorem CallEdit.edit_tables (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (entry : List ssa.ValId) :
    ViewLock.ExportsRel (edit.rel p0 source) (edit.view p0 entry) source.exports target.exports ∧
      ViewLock.FunsRel (edit.rel p0 source) (edit.view p0 entry) source.funs target.funs ∧
      target.atomTable = source.atomTable ∧ target.exports = (edit.layout p0).exports source.exports ∧
      target.funs = (edit.layout p0).closures source.funs := by
  obtain ⟨exports, funs, atoms⟩ := (edit.functionEdit p0).reference_tables (edit.linked_closures p0) lowS lowT
  refine ⟨fun m n a => ⟨fun pc' found => ?_, fun found => ?_, fun found => ?_⟩, ⟨fun m i entry' found => ?_, by rw [funs]; exact PcLayout.closure_signatures _ _⟩, atoms,
    exports, funs⟩
  · rw [exports] at found
    unfold PcLayout.exports at found
    cases sourceAt : source.exports m n a with
    | function pc =>
      rw [sourceAt] at found
      cases found
      have placedEntry := linked_reference_function_entry lowS entries sourceAt
      obtain ⟨h, placed⟩ := id placedEntry
      exact ⟨pc, rfl, ⟨rfl, rfl, entry_code lowS placedEntry⟩, edit.entry_view p0 entry placed⟩
    | builtin => rw [sourceAt] at found; cases found
    | undefined => rw [sourceAt] at found; cases found
  · rw [exports] at found
    unfold PcLayout.exports at found
    cases sourceAt : source.exports m n a <;> rw [sourceAt] at found <;> cases found
  · rw [exports] at found
    unfold PcLayout.exports at found
    cases sourceAt : source.exports m n a <;> rw [sourceAt] at found <;> cases found
  · rw [funs] at found
    unfold PcLayout.closures at found
    cases sourceAt : source.funs m i with
    | none => rw [sourceAt] at found; cases found
    | some fe =>
      rw [sourceAt] at found
      cases Option.some.inj found
      have placedEntry := linked_reference_closure_entry lowS sourceAt
      obtain ⟨h, placed⟩ := id placedEntry
      exact ⟨fe, rfl, rfl, ⟨rfl, rfl, entry_code lowS placedEntry⟩, edit.entry_view p0 entry placed⟩

omit lowS lowT in
/-- Inside a placed function other than the caller, the layout is a
translation. -/
theorem CallEdit.layout_inside {h : ssa.SsaFunction} {m b : Nat}
    (placed : (h, b) ∈ moduleLayout { p0 with functions := before } m) (other : (h, b) ≠ (edit.caller, edit.base p0)) :
    ∃ relocated, ∀ x, b ≤ x → x < blockPc h b h.blocks.val.length → edit.layout p0 m x = relocated + (x - b) := by
  obtain ⟨tgt, _, paired⟩ := SinkLayout.forall₂_member ((edit.functionEdit p0).located_functions m) placed
  have hMod := (SinkLayout.moduleLayout_member placed).2
  refine ⟨tgt.2, fun x low high => ?_⟩
  have different : h.mod_atom.val ≠ (edit.functionEdit p0).original.mod_atom.val ∨
      b ≠ (edit.functionEdit p0).referenceBase := by
    by_cases sameModule : h.mod_atom.val = (edit.functionEdit p0).original.mod_atom.val
    · refine .inr fun sameBase => ?_
      cases paired with
      | selected => exact other rfl
      | otherModule otherM => exact otherM sameModule
      | before prior =>
        change blockPc h b h.blocks.val.length ≤ edit.base p0 at prior
        change b = edit.base p0 at sameBase
        omega
      | after _ later =>
        change blockPc (edit.functionEdit p0).original (edit.functionEdit p0).referenceBase
          (edit.functionEdit p0).original.blocks.val.length ≤ b at later
        have := blockPc_end_gt (edit.base p0) (edit.caller_nonempty)
        change edit.base p0 < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length at this
        change blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length ≤ b at later
        change b = edit.base p0 at sameBase
        omega
    · exact .inl sameModule
  obtain ⟨_, _, moved⟩ := FunctionPlacement.unchanged_position (run := edit.functionEdit p0)
    (f := h) (g := tgt.1) (relocated := tgt.2) (by simpa using paired) different low high
  rw [hMod] at moved
  exact moved

/-- **Outside the caller, the source block and its moved copy step in
lockstep**, unless it returns or tail calls into an edited caller. -/
theorem CallEdit.outside_lock (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (entry : List ssa.ValId) {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
    (runtime : Runtime World) {s t : State World}
    (related : Related (edit.rel p0 source) (edit.view p0 entry) wrapC editC (Flagged source) s t)
    (outside : ¬ edit.InCaller p0 s.frame.point)
    (plainStack : ∀ term, (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some (.control term) →
      (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨ callMode term = some .tail →
      Stack (edit.rel p0 source) (edit.view p0 entry) wrapC editC (Flagged source) false s.stack t.stack) :
    LockStep (edit.rel p0 source) (edit.view p0 entry) wrapC editC (Flagged source)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨exportsRel, funsRel, _, _, _⟩ := edit.edit_tables p0 lowS lowT entries entry
  obtain ⟨sameModule, tpc, block, readS⟩ := related.frame.point
  rcases edit.outside_block p0 lowS lowT readS outside with
    ⟨h, b, code, placed, hMod, link, resolve, low, high, located, readT⟩
  have size := CoreToFullSsa.function_size_eq_blockPc0 code.lowered
  have span := CoreToFullSsa.blockPc_eq_add_zero_local h b h.blocks.val.length
  have other : (h, b) ≠ (edit.caller, edit.base p0) := by
    intro same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact outside ⟨hMod.symm, low, by
      show s.frame.point.pc < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length
      rw [span, ← size]; exact high⟩
  obtain ⟨relocated, translation⟩ := edit.layout_inside p0 placed other
  have stepS : step runtime source s = exec runtime source s block := by
    unfold FullSsa.step
    simp only [State.currentModule, readS]
  have stepT : step runtime target t =
      exec runtime target t (rewriteBlock (edit.layout p0 s.frame.point.modAtom) id block) := by
    unfold FullSsa.step
    simp only [State.currentModule, sameModule, tpc, readT]
  rw [stepS, stepT]
  have inside : b ≤ s.frame.point.pc ∧ s.frame.point.pc < b + code.compiled.size := ⟨low, high⟩
  have readG : (source.blocks h.mod_atom.val)[s.frame.point.pc]? = some block := by rw [hMod]; exact readS
  have le : RegLe t.frame.regs s.frame.regs := related.frame.regs.2 outside
  have within (x : Nat) (range : b ≤ x ∧ x < b + code.compiled.size) :
      edit.rel p0 source ⟨s.currentModule, x⟩ ⟨s.currentModule, edit.layout p0 s.currentModule x⟩ ∧
        ¬ edit.InCaller p0 ⟨s.currentModule, x⟩ ∧
        edit.layout p0 s.currentModule x = relocated + (x - b) := by
    obtain ⟨blockX, readX, _⟩ := code.instruction_location (pc := x) range
    rw [hMod] at readX
    refine ⟨⟨rfl, rfl, blockX, readX⟩, edit.outside_of_placed p0 placed other range.1 (by omega),
      translation x range.1 (by omega)⟩
  have here := translation s.frame.point.pc low (by omega)
  have viewLe (x : Nat) (range : b ≤ x ∧ x < b + code.compiled.size) {rt rs : RegFile} (le' : RegLe rt rs) :
      edit.view p0 entry ⟨s.currentModule, x⟩ rt rs :=
    ⟨fun inC => absurd inC (within x range).2.1, fun _ => le'⟩
  have nextRel (range : b ≤ s.frame.point.pc + 1 ∧ s.frame.point.pc + 1 < b + code.compiled.size) :
      edit.rel p0 source ⟨s.currentModule, s.frame.point.pc + 1⟩ ⟨s.currentModule, t.frame.point.pc + 1⟩ := by
    obtain ⟨relNext, _, layoutNext⟩ := within _ range
    have nextEq : t.frame.point.pc + 1 = edit.layout p0 s.currentModule (s.frame.point.pc + 1) := by
      rw [layoutNext, tpc, show edit.layout p0 s.frame.point.modAtom s.frame.point.pc = relocated + (s.frame.point.pc - b)
        from here]
      omega
    rw [nextEq]
    exact relNext
  have resumesAt (dsts : List Nat)
      (range : b ≤ s.frame.point.pc + 1 ∧ s.frame.point.pc + 1 < b + code.compiled.size)
      (member : ∃ writes, (s.frame.point.pc + 1, writes) ∈ referenceSuccessors s.frame.point.pc block) :
      Resumes (edit.rel p0 source) (edit.view p0 entry) (Flagged source) s t dsts := by
    refine ⟨⟨?_, ?_, ?_, related.frame.handlers, related.frame.targetHandlers⟩, fun values tr written => ?_,
      fun flagged => ?_⟩
    · simp only [State.advance, State.atPc]
      rw [sameModule]
      exact nextRel range
    · simp only [State.advance, State.atPc]
      exact sameModule
    · exact viewLe _ range le
    · obtain ⟨sr, writtenS, le'⟩ := le.writeMany written
      exact ⟨sr, writtenS, viewLe _ range le'⟩
    · obtain ⟨writes, member⟩ := member
      exact flagged.stay readS member
  refine related.block runtime exportsRel funsRel (ViewLock.moved_rewrite _ id (reference_code_shape lowS readS))
    ⟨fun op _ v found => le.read found, fun body isPrim => ?_, fun body fb isPrim failure => ?_,
      fun term x isControl found => ?_, fun term isControl e member => ?_,
      fun term mode isControl found notTail => ?_, fun cost isCheck => ?_,
      fun term isControl returns => plainStack term (by rw [← isControl]; exact readS) returns,
      fun body isPrim flagged => ?_, fun term isControl isTail flagged => ?_⟩
  · subst isPrim
    obtain ⟨writes, member⟩ := next_successor (pc := s.frame.point.pc) (.inl ⟨body, rfl⟩)
    have range := successor_inside code inside readG member
    exact ⟨nextRel range, fun defs => viewLe _ range (le.foldWrites _)⟩
  · subst isPrim
    have range := successor_inside code inside readG (exit_successor (pc := s.frame.point.pc) failure)
    obtain ⟨relX, _, layoutX⟩ := within _ range
    refine ⟨relX, viewLe _ range le, ?_⟩
    rw [tpc, show edit.layout p0 s.frame.point.modAtom s.frame.point.pc = relocated + (s.frame.point.pc - b)
      from here]
    change edit.layout p0 s.currentModule fb ≤ _ ↔ _
    rw [layoutX]
    omega
  · subst isControl
    have direct := located.direct_entry link resolve
    cases term
    all_goals simp only [callTarget, reduceCtorEq, Option.some.injEq] at found
    all_goals subst found
    all_goals simp only [DirectEntry] at direct
    all_goals rw [hMod] at direct
    all_goals obtain ⟨g', placedG⟩ := id direct
    all_goals exact ⟨⟨rfl, rfl, entry_code lowS direct⟩, edit.entry_view p0 entry placedG⟩
  · subst isControl
    obtain ⟨writes, edge⟩ := edge_successor (pc := s.frame.point.pc) member
    have range := successor_inside code inside readG edge
    obtain ⟨relX, _, layoutX⟩ := within _ range
    refine ⟨relX, fun pairs _ => viewLe _ range (le.foldWrites pairs), ?_, fun flagged => flagged.stay readS edge⟩
    rw [tpc, show edit.layout p0 s.frame.point.modAtom s.frame.point.pc = relocated + (s.frame.point.pc - b)
      from here]
    change edit.layout p0 s.currentModule e.target ≤ _ ↔ _
    rw [layoutX]
    omega
  · subst isControl
    obtain ⟨writes, member⟩ := next_successor (pc := s.frame.point.pc) (.inr ⟨term, rfl, .inl ⟨mode, found, notTail⟩⟩)
    exact resumesAt _ (successor_inside code inside readG member) ⟨writes, member⟩
  · subst isCheck
    obtain ⟨writes, member⟩ := next_successor (pc := s.frame.point.pc) (.inr ⟨_, rfl, .inr ⟨cost, rfl⟩⟩)
    exact resumesAt _ (successor_inside code inside readG member) ⟨writes, member⟩
  · subst isPrim
    obtain ⟨writes, member⟩ := next_successor (pc := s.frame.point.pc) (.inl ⟨body, rfl⟩)
    exact ⟨flagged.stay readS member, fun fb failure => flagged.stay readS (exit_successor failure)⟩
  · subst isControl
    exact flagged.tail_free readS isTail

end Code


/-- **Along the production `sroa` pass, every call edit's programs step in
lockstep outside its caller.** Along the actual plan sequence of
`opt.sroa.sroa`, for every call edit of an application's chain, a source
block outside the edited caller and its moved copy step in lockstep from
related states, unless the block returns or tail calls into an edited
caller. -/
theorem sroa_edit_outside_lockstep {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {s s' : ssa.SsaProgram}, PlanStep plans callers i s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          ∀ {b c : Functions} {gi : Usize} {tuple : ssa.ValId}
            (edit : CallEdit b c gi fi s.functions.len arity tuple),
            CallChain fi s.functions.len arity out.installed b → CallChain fi s.functions.len arity c s'.functions →
            ∀ {external : Exports} {source target : Program},
              CoreToFullSsa.program (funIndex := none) { s with functions := b } external = some source →
              CoreToFullSsa.program (funIndex := none) { s with functions := c } ((edit.layout s).exports external) = some target →
              ReferenceExternalEntries { s with functions := b } external →
              ∀ (entry : List ssa.ValId) {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
                (runtime : Runtime World) {σ τ : State World},
                Related (edit.rel s source) (edit.view s entry) wrapC editC (Flagged source) σ τ →
                ¬ edit.InCaller s σ.frame.point →
                (∀ term, (source.blocks σ.frame.point.modAtom)[σ.frame.point.pc]? = some (.control term) →
                  (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨
                    callMode term = some .tail →
                  Stack (edit.rel s source) (edit.view s entry) wrapC editC (Flagged source) false σ.stack τ.stack) →
                LockStep (edit.rel s source) (edit.view s entry) wrapC editC (Flagged source)
                  (step runtime source σ) (step runtime target τ) := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro _ _ _ _ edit _ _ _ _ _ lowS lowT entries entry _ _ runtime _ _ related outside plainStack
    exact edit.outside_lock _ lowS lowT entries entry runtime related outside plainStack

end BeamcProofs.Opt.Extracted.Sroa
