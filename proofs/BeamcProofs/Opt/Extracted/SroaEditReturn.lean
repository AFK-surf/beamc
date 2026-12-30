import BeamcProofs.Opt.Extracted.SroaEditCall
/-
  The edited return.

  A frame above an edited caller returns some values. The target writes
  them into the caller's result registers and resumes after the call. The
  source writes them into the wrapper's result registers, runs the wrapper's
  heap check, builds the tuple and returns it into the caller's tuple
  register, resuming after the call too. Then the target's results are the
  tuple's elements, one per result (`CallEdit.edited_return`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode callTarget edges)
open BeamcProofs.Opt.Extracted.ViewLock (Related LockStep Stack Resumes BlockLanding)
open BeamcProofs.Opt.Extracted.SinkLock (charge_erased)
open SinkLayout (UniqueDefs Defines)

variable {World : Type}

/-- Writing as many values as registers succeeds. -/
theorem writeMany_some {regs : RegFile} {dsts : List Nat} {values : List FullVal} (lengths : values.length = dsts.length) :
    ∃ regs', regs.writeMany dsts values = some regs' := by
  induction dsts generalizing regs values with
  | nil =>
    cases values with
    | nil => exact ⟨regs, rfl⟩
    | cons => simp at lengths
  | cons d rest ih =>
    cases values with
    | nil => simp at lengths
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      simp only [RegFile.writeMany]
      exact ih lengths

/-- Writing registers keeps every other register. -/
theorem writeMany_other {regs regs' : RegFile} {dsts : List Nat} {values : List FullVal}
    (written : regs.writeMany dsts values = some regs') {r : Nat} (notIn : r ∉ dsts) : regs' r = regs r := by
  induction dsts generalizing regs values with
  | nil =>
    cases values with
    | nil => simp only [RegFile.writeMany, Option.some.injEq] at written; rw [written]
    | cons => simp [RegFile.writeMany] at written
  | cons d rest ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons v vs =>
      simp only [RegFile.writeMany] at written
      rw [ih written (fun member => notIn (List.mem_cons_of_mem _ member))]
      simp only [RegFile.write]
      split
      · rename_i same
        exact absurd (same ▸ List.mem_cons_self) notIn
      · rfl

/-- A successful `mapM` returns the image of each element. -/
theorem mapM_get {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (mapped : xs.mapM f = some ys)
    {k : Nat} {x : α} (at_ : xs[k]? = some x) : ∃ y, ys[k]? = some y ∧ f x = some y := by
  induction xs generalizing ys k with
  | nil => simp at at_
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨first, firstAt, others, othersAt, rfl⟩ := mapped
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      exact ⟨first, rfl, firstAt⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at at_ ⊢
      exact ih othersAt at_

/-- A successful write has one value per register. -/
theorem writeMany_lengths {regs regs' : RegFile} {dsts : List Nat} {values : List FullVal}
    (written : regs.writeMany dsts values = some regs') : values.length = dsts.length := by
  induction dsts generalizing regs values with
  | nil => cases values with
    | nil => rfl
    | cons => simp [RegFile.writeMany] at written
  | cons d rest ih => cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons v vs =>
      simp only [RegFile.writeMany] at written
      simp [ih written]

/-- An edited stack has the wrapper's continuation and the edited caller's
on top. -/
theorem _root_.BeamcProofs.Opt.Extracted.ViewLock.Stack.edited_inv {rel : Point → Point → Prop}
    {view : Point → RegFile → RegFile → Prop} {wrapC : Continuation → Prop}
    {editC : Continuation → Continuation → Prop} {flagged : Point → Prop} {S T : List Continuation}
    (stack : Stack rel view wrapC editC flagged true S T) :
    ∃ cw c c' S' T' b, S = cw :: c :: S' ∧ T = c' :: T' ∧ wrapC cw ∧ editC c c' ∧
      Stack rel view wrapC editC flagged b S' T' ∧ (b = true → flagged c.frame.point) := by
  cases stack with
  | edited wrapped edited rest flag => exact ⟨_, _, _, _, _, _, rfl, rfl, wrapped, edited, rest, flag⟩

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

section Code

variable {source target : Program}

/-- **A return into an edited caller matches the wrapper's epilogue.** -/
theorem CallEdit.edited_return (code : ReferenceEditCode (edit.functionEdit p0) source target)
    {wB : Nat} {resW : List Nat} {words : Nat} {resultOps : List Operand} {boxedSlot : Nat} {boxedOp : Operand}
    (gcAt : (source.blocks edit.module)[wB + 1]? = some (.prim ⟨.gcSafepoint words, [], [], none⟩))
    (tupleAt : (source.blocks edit.module)[wB + 2]? = some (.prim ⟨.makeTuple, resultOps, [boxedSlot], none⟩))
    (retAt : (source.blocks edit.module)[wB + 3]? = some (.control (.retMany [boxedOp])))
    (readBack : ∀ (regs regs' : RegFile) (values : List FullVal), regs.writeMany resW values = some regs' →
      resultOps.mapM (Operand.read regs') = some values)
    (boxedRead : ∀ (regs : RegFile) (v : FullVal), boxedOp.read (regs.write boxedSlot v) = some v)
    (resultsLength : resW.length = (edit.resultRegs code.original.entry.params.val).length)
    (increasing : ∀ (i j : Nat) (hi : i < (edit.resultRegs code.original.entry.params.val).length)
      (hj : j < (edit.resultRegs code.original.entry.params.val).length), i < j →
      (edit.resultRegs code.original.entry.params.val)[i] < (edit.resultRegs code.original.entry.params.val)[j])
    (callNext : edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos + 1) =
      edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos) + 1)
    (runtime : Runtime World) {s t : State World}
    (related : Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
      (edit.EditCont p0 code.original.entry.params.val) (Flagged source) s t)
    (edited : Stack (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
      (edit.EditCont p0 code.original.entry.params.val) (Flagged source) true s.stack t.stack)
    (values : List FullVal) :
    returnValues t values = .stuck ∨ ∃ t' trace s', returnValues t values = .next [] t' ∧
      (∃ sw, returnValues s values = .next [] sw ∧ Segment (step runtime source) sw 3 trace s') ∧
      Related (edit.rel p0 source) (edit.view p0 code.original.entry.params.val) (edit.WrapCont wB resW)
        (edit.EditCont p0 code.original.entry.params.val) (Flagged source) s' t' ∧
      eraseInternalEvents trace = [] := by
  obtain ⟨cw, c, c', S', T', b, sStack, tStack, wrapped, editedC, rest, flag⟩ := edited.edited_inv
  obtain ⟨cwPoint, cwDsts, cwHandlers⟩ := wrapped
  obtain ⟨cPoint, cDsts, cHandlers, c'Point, c'Dsts, c'Handlers, regsC⟩ := editedC
  cases writtenT : c'.frame.regs.writeMany (edit.resultRegs code.original.entry.params.val) values with
  | none =>
    left
    unfold FullMachine.returnValues
    rw [tStack]
    simp [c'Dsts, writtenT]
  | some tr =>
    right
    have lengths := writeMany_lengths writtenT
    obtain ⟨sr, writtenS⟩ := writeMany_some (regs := cw.frame.regs) (lengths.trans resultsLength.symm)
    let sw : State World := ⟨{ cw.frame with regs := sr }, c :: S', s.process⟩
    have stepW : returnValues s values = .next [] sw := by
      unfold FullMachine.returnValues
      rw [sStack]
      simp [cwDsts, writtenS, sw]
    have swModule : sw.currentModule = edit.module := by
      change cw.frame.point.modAtom = _
      rw [cwPoint]
    have swPc : sw.frame.point.pc = wB + 1 := by
      change cw.frame.point.pc = _
      rw [cwPoint]
    let sw2 := sw.advance
    have step1 : step runtime source sw = .next [.evGcSafepoint words] sw2 := by
      unfold FullSsa.step
      rw [swModule, swPc, gcAt]
      exact gc_step runtime sw words
    let sw3 := sw2.advance.withRegs (sw2.frame.regs.write boxedSlot (.tuple values))
    have step2 : step runtime source sw2 = .next [] sw3 := by
      unfold FullSsa.step
      have module2 : sw2.currentModule = edit.module := swModule
      have pc2 : sw2.frame.point.pc = wB + 2 := by
        change sw.frame.point.pc + 1 = _
        rw [swPc]
      rw [module2, pc2, tupleAt]
      exact make_tuple_exec runtime sw2 (readBack cw.frame.regs sr values writtenS)
    let newRegs := c.frame.regs.write (CoreToFullSsa.slot code.original.entry.params.val tuple) (.tuple values)
    let s' : State World := ⟨{ c.frame with regs := newRegs }, S', s.process⟩
    have step3 : step runtime source sw3 = .next [] s' := by
      unfold FullSsa.step
      have module3 : sw3.currentModule = edit.module := swModule
      have pc3 : sw3.frame.point.pc = wB + 3 := by
        change sw.frame.point.pc + 1 + 1 = _
        rw [swPc]
      rw [module3, pc3, retAt]
      have readBoxed : boxedOp.read sw3.frame.regs = some (.tuple values) := boxedRead _ _
      simp only [exec, FullSsa.execTerm, List.mapM_cons, List.mapM_nil, readBoxed]
      unfold FullMachine.returnValues
      simp [sw3, sw2, sw, State.advance, State.atPc, State.withRegs, cDsts, RegFile.writeMany, s']
      rfl
    let t' : State World := ⟨{ c'.frame with regs := tr }, T', t.process⟩
    have stepT : returnValues t values = .next [] t' := by
      unfold FullMachine.returnValues
      rw [tStack]
      simp [c'Dsts, writtenT, t']
    have colInside := (List.getElem?_eq_some_iff.mp edit.originalAt).1
    have range := SinkLayout.position_range edit.caller (edit.base p0) edit.oldAt (i := edit.index.val + 1) colInside
    have nextPc : posPc edit.caller (edit.base p0) edit.callPos + 1 =
        blockPc edit.caller (edit.base p0) edit.block.val + (edit.index.val + 1) := by
      simp [posPc, Nat.add_assoc]
    have contains : code.original.cfg.contains (posPc edit.caller (edit.base p0) edit.callPos + 1) := by
      change edit.base p0 ≤ _ ∧ _ < edit.base p0 + code.original.compiled.size
      have size := CoreToFullSsa.function_size_eq_blockPc0 code.original.lowered
      change code.original.compiled.size = blockPc edit.caller 0 edit.caller.blocks.val.length at size
      have span := CoreToFullSsa.blockPc_eq_add_zero_local edit.caller (edit.base p0) edit.caller.blocks.val.length
      rw [nextPc]
      omega
    obtain ⟨blockN, readN, _⟩ := code.original.instruction_location contains
    have nextIn : edit.InCaller p0 ⟨edit.module, posPc edit.caller (edit.base p0) edit.callPos + 1⟩ := by
      refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> rw [nextPc]
      · exact range.1
      · exact range.2
    have readBackT := writeMany_read_back increasing writtenT
    refine ⟨t', _, s', stepT, ⟨sw, stepW, .cons step1 (.cons step2 (.cons step3 (.nil s')))⟩, ?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_, cHandlers, c'Handlers⟩, ⟨b, rest, flag⟩, related.process, ?_, ?_⟩
      · show edit.rel p0 source c.frame.point c'.frame.point
        rw [cPoint, c'Point]
        exact ⟨rfl, callNext.symm, blockN, readN⟩
      · show c'.frame.point.modAtom = c.frame.point.modAtom
        rw [cPoint, c'Point]
      · show edit.view p0 code.original.entry.params.val c.frame.point tr newRegs
        rw [cPoint]
        refine ⟨fun _ => ⟨fun r v found notR notD notT => ?_, fun _ => ⟨values, ?_, lengths, ?_⟩⟩,
          fun notIn => absurd nextIn notIn⟩
        · rw [writeMany_other writtenT notR] at found
          have kept := regsC.1 r v found notR notD notT
          simp only [newRegs, RegFile.write, Ne.symm notT, ↓reduceIte]
          exact kept
        · simp [newRegs, RegFile.write]
        · intro k r v at_ found
          obtain ⟨y, yAt, rRead⟩ := mapM_get readBackT at_
          rw [found] at rRead
          cases Option.some.inj rRead
          exact yAt
      · intro x member
        exact related.saved x (by rw [sStack]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
      · intro x member
        exact related.savedTarget x (by rw [tStack]; exact List.mem_cons_of_mem _ member)
    · simp [eraseInternalEvents]

end Code

end BeamcProofs.Opt.Extracted.Sroa
