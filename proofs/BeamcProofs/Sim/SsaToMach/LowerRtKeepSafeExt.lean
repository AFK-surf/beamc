/-
`keep_safe` on `programExt` (L-EXT, L6-2): in the full-form translation, every row the strip
policy omits is an erasable runtime check, as on the reference translation
(`LowerRtReductionLink.keep_safe`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtReductionLinkExt

namespace BeamcProofs.Sim.SsaToMach.LowerRtReductionLink

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted
open Opt.Extracted.CoreToFullSsa (blockPc ExtFunctionCode programExt instrExt programExt_function_code
  functionExt_position extMember extMember_sized)
open Opt.Extracted.Pipeline (replaceFunction)
open Opt.FullPassSound
open LowerRtPlacement (RuntimeCheck)
open LowerRtReductionTrace (RemovesOnlyChecks ErasableCheck)

/-- A reduction check translates to its check row. -/
theorem instrExt_redsCheck (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (cost : U32) (link : CoreToFullSsa.Link) (resume : Option FullSsa.Edge) :
    instrExt names f base entry (.RedsCheck cost) link resume =
      some (.control (.checkReductions cost.val)) := by
  simp [instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr]

/-- A heap check translates to its safepoint row. -/
theorem instrExt_heapCheck (names : CoreToFullSsa.ExtCtx) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (words : U32) (link : CoreToFullSsa.Link) (resume : Option FullSsa.Edge) :
    instrExt names f base entry (.HeapCheck words) link resume =
      some (.prim ⟨.gcSafepoint words.val, [], [], none⟩) := by
  simp [instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, CoreToFullSsa.primitiveBlock,
    CoreToFullSsa.lowerPrimitive, CoreToFullSsa.rawFailure]

/-- **`keep_safe` on `programExt`**: the strip of one kind of check omits only rows that are
erasable checks of the linked full-form program. -/
theorem keep_safe_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (check : RuntimeCheck) {p : ssa.SsaProgram} {slot : Usize}
    {f : ssa.SsaFunction} (atSlot : p.functions.val[slot.val]? = some f)
    {source : FullSsa.Program} {external : Exports}
    (before : programExt p external funIndex = some source) :
    RemovesOnlyChecks ((stripEdit (checkFilter check) atSlot).keepPc
      (stripEdit (checkFilter check) atSlot).referenceBase) source := by
  intro m pc omitted
  have sameModule : m = f.mod_atom.val := by
    by_contra different
    rw [(stripEdit (checkFilter check) atSlot).keepPc_other_module _ _ _ different] at omitted
    contradiction
  subst sameModule
  have start : (stripEdit (checkFilter check) atSlot).referenceBase ≤ pc := by
    by_contra beyond
    rw [(stripEdit (checkFilter check) atSlot).keepPc_before _ _ _ (by omega)] at omitted
    contradiction
  have finish : pc < blockPc f (stripEdit (checkFilter check) atSlot).referenceBase f.blocks.val.length := by
    by_contra beyond
    have endAt := (stripEdit (checkFilter check) atSlot).keepPc_after (stripEdit (checkFilter check) atSlot).referenceBase f.mod_atom.val pc (Nat.le_of_not_gt beyond)
    exact Bool.noConfusion (omitted.symm.trans endAt)
  obtain ⟨code, link, names⟩ := programExt_function_code before (List.mem_of_getElem? atSlot)
    (stripEdit (checkFilter check) atSlot).selected_locations.1
  have endEq := extMember_sized p (CoreToFullSsa.programLink p funIndex) f (stripEdit (checkFilter check) atSlot).referenceBase code.compiled
    (by simpa [extMember, ← names, ← link] using code.lowered)
  have inRange : pc - (stripEdit (checkFilter check) atSlot).referenceBase < code.compiled.size := by omega
  obtain ⟨actual, hact⟩ : ∃ a, code.compiled[pc - (stripEdit (checkFilter check) atSlot).referenceBase]? = some a :=
    ⟨_, Array.getElem?_eq_getElem inRange⟩
  have read := code.codeRead _ inRange
  rw [hact, show (stripEdit (checkFilter check) atSlot).referenceBase + (pc - (stripEdit (checkFilter check) atSlot).referenceBase) = pc by omega] at read
  obtain ⟨row, block, index, blockAt, pcEq, origin⟩ := functionExt_position code.entryRead code.lowered hact
  rw [show (stripEdit (checkFilter check) atSlot).referenceBase + (pc - (stripEdit (checkFilter check) atSlot).referenceBase) = pc by omega] at pcEq
  rcases origin with ⟨i, atI, translated⟩ | ⟨atEnd, _⟩
  · have inside : index < block.instrs.val.length := (List.getElem?_eq_some_iff.mp atI).1
    have rowPolicy := (stripEdit (checkFilter check) atSlot).keepPc_instruction (stripEdit (checkFilter check) atSlot).referenceBase (block := block) blockAt inside.le
    change (stripEdit (checkFilter check) atSlot).keepPc (stripEdit (checkFilter check) atSlot).referenceBase f.mod_atom.val (blockPc f (stripEdit (checkFilter check) atSlot).referenceBase row + index) = _
      at rowPolicy
    rw [← pcEq, if_pos inside, omitted] at rowPolicy
    have skip : check.keepInstruction i = false := by
      simpa [stripEdit, retainRow, checkFilter, blockAt, atI] using rowPolicy.symm
    refine ⟨actual, read, ?_⟩
    cases check <;> cases i <;> simp only [RuntimeCheck.keepInstruction, reduceCtorEq] at skip
    · rw [instrExt_redsCheck] at translated
      cases Option.some.inj translated
      exact .reductions _
    · rw [instrExt_heapCheck] at translated
      cases Option.some.inj translated
      exact .heap _
  · have rowPolicy := (stripEdit (checkFilter check) atSlot).keepPc_instruction (stripEdit (checkFilter check) atSlot).referenceBase (block := block) blockAt
      (Nat.le_of_eq atEnd)
    change (stripEdit (checkFilter check) atSlot).keepPc (stripEdit (checkFilter check) atSlot).referenceBase f.mod_atom.val (blockPc f (stripEdit (checkFilter check) atSlot).referenceBase row + index) = _
      at rowPolicy
    rw [← pcEq, atEnd, if_neg (Nat.lt_irrefl _), omitted] at rowPolicy
    contradiction

end BeamcProofs.Sim.SsaToMach.LowerRtReductionLink
