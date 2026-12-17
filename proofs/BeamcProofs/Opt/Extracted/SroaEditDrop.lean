import BeamcProofs.Opt.Extracted.SroaEditTerm
/-
  A dropped projection is a step of the source alone, and the retained
  positions of the caller step in lockstep.

  At a dropped projection the call dominates, so the source's tuple has one
  element per result and the projection's index is in range: the source
  writes the destination and moves on, while the target stays at the next
  retained instruction (`CallEdit.drop_step`). At a retained position other
  than the edited call, the caller's block and the edited caller's step in
  lockstep (`CallEdit.caller_lock`).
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
open SinkLayout (UniqueDefs Defines)

variable {World : Type} {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

section Code

variable {external : Exports} {source target : Program}
  (lowS : CoreToFullSsa.program (funIndex := none) { p0 with functions := before } external = some source)
  (lowT : CoreToFullSsa.program (funIndex := none) { p0 with functions := after } ((edit.layout p0).exports external) = some target)
include lowS lowT

omit lowT in
/-- **A dropped projection is a step of the source alone.** -/
theorem CallEdit.drop_step (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC
      (Flagged source) s t)
    {row col : Nat} {blk : ssa.SsaBlock} {d : ssa.ValId} {i : U32}
    (rowAt : edit.caller.blocks.val[row]? = some blk) (colAt : blk.instrs.val[col]? = some (.TupleGet d tuple i))
    (moduleAt : s.frame.point.modAtom = edit.module)
    (atPc : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + col) :
    ∃ s', step runtime source s = .next [] s' ∧
      Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC (Flagged source) s' t := by
  obtain ⟨unique, below, inScope, _, _⟩ := ready
  let entry := code.original.entry.params.val
  obtain ⟨sameModule, tpc, _⟩ := related.frame.point
  have colInside := (List.getElem?_eq_some_iff.mp colAt).1
  have rowInside := (List.getElem?_eq_some_iff.mp rowAt).1
  have posIn (k : Nat) (within : k ≤ blk.instrs.val.length) :
      edit.InCaller p0 ⟨s.frame.point.modAtom, blockPc edit.caller (edit.base p0) row + k⟩ :=
    ⟨moduleAt, (SinkLayout.position_range edit.caller (edit.base p0) rowAt within).1,
      (SinkLayout.position_range edit.caller (edit.base p0) rowAt within).2⟩
  have inside : edit.InCaller p0 s.frame.point := by
    have := posIn col (Nat.le_of_lt colInside)
    rw [← atPc] at this
    exact this
  have uValid : Valid edit.caller (row, col) := ⟨rowInside, by
    simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]; exact Nat.le_of_lt colInside⟩
  obtain ⟨initial, args, run⟩ := edit.caller_position p0 lowS entries code reached inside
  obtain ⟨u, uValid', uPc, uReach⟩ := reference_position code.original run
  obtain rfl : u = (row, col) := pos_pc_inj uValid' uValid (uPc.symm.trans atPc)
  let ts := edit.tupleSite rowAt colAt
  have notCall : (row, col) ≠ edit.callPos := by
    intro same
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    rw [edit.oldAt] at rowAt
    cases Option.some.inj rowAt
    rw [edit.originalAt] at colAt
    obtain ⟨ids, callee, single, shape⟩ := edit.onlyResult
    rw [shape] at colAt
    cases colAt
  -- The call dominates the projection, so the tuple has one element per result.
  obtain ⟨usG, listedG, valG⟩ := tuple_get_uses d tuple i
  obtain ⟨b', p', definesT, domT⟩ :=
    inScope row blk rowAt col _ usG colAt uReach listedG tuple (by rw [valG]; simp)
  obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique definesT ts.defines_call
  have callDom : edit.CallDom p0 s.frame.point.pc := by
    refine ⟨(row, col), uValid, atPc.symm, ?_⟩
    rw [sameB, sameP] at domT
    exact domT
  have viewHere := related.frame.regs.1 inside
  obtain ⟨vs, tupleRead, length, _⟩ := viewHere.2 callDom
  have inRange : i.val < vs.length := by
    have allowed := (recorded blk (List.mem_of_getElem? rowAt)).instructions _ (List.mem_of_getElem? colAt)
    simp only [AllowedTupleUse] at allowed
    have := allowed trivial
    rw [length]
    simp only [CallEdit.resultRegs, List.length_map, edit.allocations.count]
    exact this
  obtain ⟨value, element⟩ : ∃ value, vs[i.val]? = some value := ⟨_, List.getElem?_eq_getElem inRange⟩
  -- The source projection writes the element.
  obtain ⟨actual, readS, loweredS⟩ := code.original.instruction_at rowAt colAt
  have actualIs : actual = .prim ⟨.tupleGet i.val, [CoreToFullSsa.operand entry tuple],
      [CoreToFullSsa.slot entry d], none⟩ := (Option.some.inj loweredS).symm
  subst actualIs
  have readHere : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.prim ⟨.tupleGet i.val,
      [CoreToFullSsa.operand entry tuple], [CoreToFullSsa.slot entry d], none⟩) := by
    change (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = _
    rw [moduleAt, atPc]
    exact readS
  have eval : Prim.eval runtime s.currentModule s.process (.tupleGet i.val) [.tuple vs] =
      .values [value] s.process := by
    change (match vs[i.val]? with
      | some selected => PrimOutcome.values [selected] s.process []
      | none => .malformed) = _
    rw [element]
  refine ⟨s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot entry d) value), ?_, ?_⟩
  · unfold FullSsa.step
    rw [readHere]
    have readOp : (CoreToFullSsa.operand entry tuple).read s.frame.regs = some (.tuple vs) := tupleRead
    simp [exec, execPrim, readOp, eval, bindResults, State.withRegs, State.advance]
  · obtain ⟨b, stack, flag⟩ := related.stack
    have source' : (edit.source row blk)[col]? = some (.TupleGet d tuple i) := by
      unfold CallEdit.source
      split
      · rename_i sameRow
        rw [List.getElem?_set_ne (fun same => notCall (Prod.ext sameRow same.symm))]
        exact colAt
      · exact colAt
    have dropKeep : edit.keep row col = false := by
      rw [edit.keep_at rowAt]
      simp [source', KeptBy]
    have layoutSame : edit.layout p0 edit.module (s.frame.point.pc + 1) =
        edit.layout p0 edit.module s.frame.point.pc := by
      have first := (edit.functionEdit p0).column_pc (block := blk) rowAt (Nat.le_of_lt colInside)
      have second := (edit.functionEdit p0).column_pc (block := blk) (column := col + 1) rowAt colInside
      change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) row + col) = _ at first
      change edit.layout p0 edit.module (blockPc edit.caller (edit.base p0) row + (col + 1)) = _ at second
      rw [atPc]
      rw [← Nat.add_assoc] at second
      rw [second, first, position_succ]
      change _ + (_ + (if edit.keep row col = true then 1 else 0)) = _
      simp [dropKeep]
    have nextValid : Valid edit.caller (row, col + 1) := ⟨rowInside, by
      simp only; rw [(List.getElem?_eq_some_iff.mp rowAt).2]; exact colInside⟩
    have nextPc : s.frame.point.pc + 1 = posPc edit.caller (edit.base p0) (row, col + 1) := by
      rw [atPc]; simp [posPc]; omega
    have nextIn : edit.InCaller p0 ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩ := by
      have := posIn (col + 1) colInside
      rw [nextPc]
      simpa [posPc, Nat.add_assoc] using this
    have nextDom : edit.CallDom p0 (s.frame.point.pc + 1) → edit.CallDom p0 s.frame.point.pc := by
      intro dom
      rw [nextPc] at dom
      have back := edit.callDom_back p0 uValid nextValid ⟨blk, rowAt, .inl ⟨colInside, rfl⟩⟩
        (fun same => by
          simp only [Prod.mk.injEq] at same
          exact notCall (Prod.ext same.1 (by simp only; omega))) dom
      rw [show posPc edit.caller (edit.base p0) (row, col) = s.frame.point.pc from atPc.symm] at back
      exact back
    have contains : code.original.cfg.contains (s.frame.point.pc + 1) := by
      change edit.base p0 ≤ s.frame.point.pc + 1 ∧ s.frame.point.pc + 1 < edit.base p0 + code.original.compiled.size
      have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
      change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
      have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
      obtain ⟨_, low, high⟩ := nextIn
      simp only at low high
      change s.frame.point.pc + 1 < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length at high
      omega
    obtain ⟨blockN, readN, _⟩ := code.original.instruction_location contains
    have notTupleD : CoreToFullSsa.slot entry d ≠ CoreToFullSsa.slot entry tuple :=
      fun same => ts.tuple_ne unique (CoreToFullSsa.slot_injective _ same).symm
    refine ⟨⟨⟨?_, ?_, blockN, ?_⟩, ?_, ⟨fun _ => ⟨fun r v found notR notD notT => ?_, fun dom => ?_⟩,
      fun notIn => absurd nextIn notIn⟩, related.frame.handlers, related.frame.targetHandlers⟩,
      ⟨b, stack, fun isB => (flag isB).stay readHere (next_successor (.inl ⟨_, rfl⟩)).choose_spec⟩,
      related.process, related.saved, related.savedTarget⟩
    · exact sameModule
    · simp only [State.advance, State.atPc, State.withRegs]
      rw [tpc, moduleAt, layoutSame]
    · simp only [State.advance, State.atPc, State.withRegs]
      rw [moduleAt]
      exact readN
    · exact sameModule
    · simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
      split
      · rename_i same
        exact absurd ⟨d, i, ⟨blk, List.mem_of_getElem? rowAt, List.mem_of_getElem? colAt⟩, same.symm⟩ notD
      · exact viewHere.1 r v found notR notD notT
    · obtain ⟨vs', tupleRead', length', elements'⟩ := viewHere.2 (nextDom dom)
      refine ⟨vs', ?_, length', elements'⟩
      simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
      split
      · rename_i same
        exact absurd same notTupleD
      · exact tupleRead'

/-- **At a retained position of the caller other than the edited call, the
caller's block and the edited caller's step in lockstep**, unless it returns
or tail calls into an edited caller. -/
theorem CallEdit.caller_lock (entries : ReferenceExternalEntries { p0 with functions := before } external)
    (code : ReferenceEditCode (edit.functionEdit p0) source target) (room : Room after)
    (ready : ScopeReady edit.caller) (recorded : Recorded edit.caller tuple arity)
    (typed : TableRespects edit.types edit.substAfter)
    {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
    (runtime : Runtime World) {s t : State World} (reached : ProgramReachable runtime source s)
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC
      (Flagged source) s t)
    (inside : edit.InCaller p0 s.frame.point)
    (kept : (edit.functionEdit p0).keepPc (edit.base p0) edit.module s.frame.point.pc = true)
    (notCall : s.frame.point.pc ≠ posPc edit.caller (edit.base p0) edit.callPos)
    (plainStack : ∀ term, (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some (.control term) →
      (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨ callMode term = some .tail →
      Stack (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC (Flagged source) false
        s.stack t.stack) :
    LockStep (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) wrapC editC (Flagged source)
      (step runtime source s) (step runtime target t) := by
  obtain ⟨_, _, block, readS⟩ := related.frame.point
  obtain ⟨moduleAt, low, high⟩ := inside
  have codeIn : code.original.cfg.contains s.frame.point.pc := by
    change edit.base p0 ≤ s.frame.point.pc ∧ s.frame.point.pc < edit.base p0 + code.original.compiled.size
    have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
    change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
    have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
    change s.frame.point.pc < blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length at high
    exact ⟨low, by omega⟩
  obtain ⟨block', readL, located⟩ := code.original.instruction_location codeIn
  have same : block' = block := by
    have readS' := readS
    rw [moduleAt] at readS'
    exact Option.some.inj (readL.symm.trans readS')
  subst same
  cases located with
  | instruction row col blk ins actual rowAt colAt position lowered =>
    have colInside := (List.getElem?_eq_some_iff.mp colAt).1
    have notCall' : (row, col) ≠ edit.callPos := by
      intro same
      apply notCall
      rw [position, ← same]
      rfl
    have source' : (edit.source row blk)[col]? = some ins := by
      unfold CallEdit.source
      split
      · rename_i sameRow
        rw [List.getElem?_set_ne (fun same => notCall' (Prod.ext sameRow same.symm))]
        exact colAt
      · exact colAt
    have keptIns : KeptBy tuple ins = true := by
      have keepAt := (edit.functionEdit p0).keepPc_instruction (edit.base p0) (block := blk) rowAt
        (Nat.le_of_lt colInside)
      change (edit.functionEdit p0).keepPc (edit.base p0) edit.module
        (blockPc edit.caller (edit.base p0) row + col) = _ at keepAt
      have position' : s.frame.point.pc = blockPc edit.caller (edit.base p0) row + col := position
      rw [← position', kept] at keepAt
      simp only [colInside, ↓reduceIte] at keepAt
      change true = edit.keep row col at keepAt
      rw [edit.keep_at rowAt] at keepAt
      simpa [source'] using keepAt.symm
    exact edit.instr_lock p0 lowS lowT entries code room ready recorded typed runtime reached related rowAt colAt
      moduleAt position lowered readS keptIns notCall'
  | terminator row blk term rowAt position lowered =>
    exact edit.term_lock p0 lowS lowT entries code room ready recorded runtime reached related rowAt moduleAt position
      lowered readS (plainStack term readS)

end Code


/-- **Along the production `sroa` pass, every call edit's caller steps in
lockstep at its retained positions, and its dropped projections are steps
of the source alone.** Along the actual plan sequence of `opt.sroa.sroa`,
for every call edit of an application's chain whose caller is scope-ready
and whose tuple is recorded, from related states inside the caller: at a
retained position other than the edited call the two blocks step in
lockstep, unless the block returns or tail calls into an edited caller; at a
dropped projection the source steps alone into related states. -/
theorem sroa_edit_caller_lockstep {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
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
              ∀ (code : ReferenceEditCode (edit.functionEdit s) source target), Room c → ScopeReady edit.caller →
              Recorded edit.caller tuple arity → TableRespects edit.types edit.substAfter →
              ∀ {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
                (runtime : Runtime World) {σ τ : State World}, ProgramReachable runtime source σ →
                Related (edit.rel s source) (edit.view s code.original.entry.params.val) wrapC editC (Flagged source)
                  σ τ →
                edit.InCaller s σ.frame.point →
                (edit.functionEdit s).keepPc (edit.base s) edit.module σ.frame.point.pc = true →
                σ.frame.point.pc ≠ posPc edit.caller (edit.base s) edit.callPos →
                (∀ term, (source.blocks σ.frame.point.modAtom)[σ.frame.point.pc]? = some (.control term) →
                  (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨
                    callMode term = some .tail →
                  Stack (edit.rel s source) (edit.view s code.original.entry.params.val) wrapC editC (Flagged source)
                    false σ.stack τ.stack) →
                LockStep (edit.rel s source) (edit.view s code.original.entry.params.val) wrapC editC
                  (Flagged source) (step runtime source σ) (step runtime target τ) := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro _ _ _ _ edit _ _ _ _ _ lowS lowT entries code room ready recorded typed _ _ runtime _ _ reached related
      inside kept notCall plainStack
    exact edit.caller_lock _ lowS lowT entries code room ready recorded typed runtime reached related inside kept
      notCall plainStack

/-- **Along the production `sroa` pass, every dropped projection of a call
edit is a step of the source alone into related states.** -/
theorem sroa_edit_drop_steps {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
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
              ∀ (code : ReferenceEditCode (edit.functionEdit s) source target), ScopeReady edit.caller →
              Recorded edit.caller tuple arity →
              ∀ {wrapC : Continuation → Prop} {editC : Continuation → Continuation → Prop}
                (runtime : Runtime World) {σ τ : State World}, ProgramReachable runtime source σ →
                Related (edit.rel s source) (edit.view s code.original.entry.params.val) wrapC editC (Flagged source)
                  σ τ →
                ∀ {row col : Nat} {blk : ssa.SsaBlock} {d : ssa.ValId} {i : U32},
                  edit.caller.blocks.val[row]? = some blk → blk.instrs.val[col]? = some (.TupleGet d tuple i) →
                  σ.frame.point.modAtom = edit.module →
                  σ.frame.point.pc = blockPc edit.caller (edit.base s) row + col →
                  ∃ σ', step runtime source σ = .next [] σ' ∧
                    Related (edit.rel s source) (edit.view s code.original.entry.params.val) wrapC editC
                      (Flagged source) σ' τ := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro _ _ _ _ edit _ _ _ _ _ lowS _ entries code ready recorded _ _ runtime _ _ reached related
      _ _ _ _ _ rowAt colAt moduleAt atPc
    exact edit.drop_step _ lowS entries code ready recorded runtime reached related rowAt colAt moduleAt atPc

end BeamcProofs.Opt.Extracted.Sroa
