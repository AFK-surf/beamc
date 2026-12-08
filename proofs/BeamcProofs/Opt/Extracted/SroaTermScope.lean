import BeamcProofs.Opt.Extracted.SroaScopeEdit
import BeamcProofs.Opt.Extracted.SinkReach
/-
  Terminator reads stay in scope across a call edit.

  In a verified function every terminator read has a definition before the
  terminator (`verified_term_scoped`). A call edit substitutes the
  terminator's reads like an instruction's, at the position past the kept
  instructions, so it keeps terminator reads in scope too
  (`CallEdit.term_scoped`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open SinkLayout (UniqueDefs DefBefore Scoped Reach)

/-- Every terminator read in a reached block has a definition before the
terminator. -/
def TermScoped (g : ssa.SsaFunction) : Prop :=
  ∀ b blk, g.blocks.val[b]? = some blk → Reach g b →
    ∀ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us → ∀ v ∈ us.val,
      DefBefore g v b blk.instrs.val.length

/-- **A verified function keeps its terminator reads in scope.** -/
theorem verified_term_scoped {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (accepted : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32) :
    TermScoped f := by
  intro b blk atB reached us listed v member
  have bInside := (List.getElem?_eq_some_iff.mp atB).1
  have bIs := (List.getElem?_eq_some_iff.mp atB).2
  obtain ⟨actual, _, lowered⟩ := code.terminator_at atB
  have notSwitch : ∀ selector kind cases default args, blk.term ≠ .Switch selector kind cases default args := by
    intro selector kind cases default args same
    rw [same] at lowered
    cases lowered
  obtain ⟨vuses, verifierRun, _⟩ :=
    (VerifyBounds.verify_code_use_lists accepted blk (List.mem_of_getElem? atB)).2
  have same : us.val = vuses.val := by
    rw [SinkLayout.opt_term_uses_eq notSwitch listed, verifierTerminatorUses_eq lowered verifierRun]
  let r : Std.Usize := UScalar.ofNatCore b (vector_index_fits bInside)
  have rVal : r.val = b := UScalar.ofNatCore_val_eq ..
  have rInside : r.val < f.blocks.val.length := rVal.symm ▸ bInside
  have reads : ssa.verify.term_uses f.blocks.val[r.val].term (alloc.vec.Vec.new ssa.ValId) = ok vuses := by
    simp only [rVal, bIs]; exact verifierRun
  obtain ⟨writer, written, scope⟩ :=
    code.verified_terminator_writer accepted fits edgesFit r rInside reads (same ▸ member)
  simp only [rVal, bIs] at scope
  exact SinkLayout.def_before_of_writer code atB (le_refl _) reached written scope

theorem keptBefore_length {α : Type} (keep : α → Bool) (xs : List α) :
    keptBefore keep xs xs.length = (xs.filter keep).length := by
  simp [keptBefore]

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

theorem CallEdit.source_length (edit : CallEdit before after gi fi wid arity tuple) (j : Nat)
    (original : ssa.SsaBlock) : (edit.source j original).length = original.instrs.val.length := by
  unfold CallEdit.source
  split <;> simp

/-- **A call edit keeps terminator reads in scope.** -/
theorem CallEdit.term_scoped (edit : CallEdit before after gi fi wid arity tuple) (unique : UniqueDefs edit.caller)
    (below : DefsBelow edit.caller) (room : Room after) (recorded : Recorded edit.caller tuple arity)
    (inScope : Scoped edit.caller) (termScoped : TermScoped edit.caller) : TermScoped edit.updated := by
  intro b row at_ reachedU us' listed v' member
  have reached := edit.reach reachedU
  obtain ⟨original, originalAt, _, term, lengthEq, _⟩ := edit.row_shape at_
  obtain ⟨initial, collected, empty, listedC, absent⟩ := (recorded original (List.mem_of_getElem? originalAt)).terminator
  have : initial = alloc.vec.Vec.new ssa.ValId := alloc.vec.Vec.ext _ _ (by rw [empty]; rfl)
  subst this
  obtain ⟨us'', listed'', mapped⟩ := SubstReads.term_subst_uses_reads term collected listedC
  rw [listed] at listed''
  cases Result.ok_injective listed''
  rw [mapped] at member
  obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp member
  have before := termScoped b original originalAt reached collected listedC v vIn
  have notTuple : v ≠ tuple := fun same => absent (same ▸ vIn)
  have position : keptBefore (KeptBy tuple) (edit.source b original) original.instrs.val.length =
      row.instrs.val.length := by
    rw [← edit.source_length b original, keptBefore_length, lengthEq]
  rw [← position]
  rcases edit.lookup_cases unique below room v with ⟨fixed, notDropped⟩ | ⟨i, w, dropped, atI, lookupW⟩
  · rw [fixed]
    exact edit.def_before_kept originalAt notTuple notDropped before
  · rw [lookupW]
    exact edit.def_before_result unique inScope originalAt reached dropped atI before

end BeamcProofs.Opt.Extracted.Sroa
