import BeamcProofs.Opt.Extracted.SroaPosEdit
/-
  One call edit keeps reads in scope at positions.

  A read the edit does not replace keeps its definition, at the image of its
  site (`CallEdit.pdef_before_kept`). A dropped destination's read becomes
  its result's: the redirected call's site dominates the projection, which
  reads the tuple, and so the position after it, which dominates the read
  (`CallEdit.pdef_before_result`). So a call edit keeps instruction and
  terminator reads in scope at positions (`CallEdit.pos_scoped`,
  `CallEdit.pos_term_scoped`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open SinkLayout (UniqueDefs Defines)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.image_start {b : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[b]? = some original) :
    edit.Image (b, 0) (b, 0) := ⟨rfl, original, at_, by simp [keptBefore]⟩

theorem CallEdit.start_kept {b : Nat} : ¬ edit.DroppedPos (b, 0) := fun ⟨_, _, _, one, _⟩ => by simp at one

/-- The position after a kept instruction is its image's. -/
theorem CallEdit.after_kept {b k : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[b]? = some original)
    {x : ssa.SsaInstr} (atX : (edit.source b original)[k]? = some x) (kept : KeptBy tuple x = true) :
    ¬ edit.DroppedPos (b, k + 1) ∧
      edit.Image (b, k + 1) (b, keptBefore (KeptBy tuple) (edit.source b original) k + 1) := by
  refine ⟨fun ⟨original', x', at', _, atX', dropped⟩ => ?_, rfl, original, at_, ?_⟩
  · rw [at_] at at'
    cases Option.some.inj at'
    simp only [Nat.add_sub_cancel] at atX'
    rw [atX] at atX'
    cases Option.some.inj atX'
    rw [kept] at dropped
    cases dropped
  · rw [keptBefore_succ _ atX]
    simp [kept]

/-- **A read the edit does not replace keeps a dominating definition.** -/
theorem CallEdit.pdef_before_kept {u u' : Pos} (canon : edit.Canon u u') {v : ssa.ValId} (notTuple : v ≠ tuple)
    (notDropped : ∀ i, ¬ Dropped edit.caller.blocks tuple v i) (before : PDefBefore edit.caller v u) :
    PDefBefore edit.updated v u' := by
  obtain ⟨b', p, defines, dom⟩ := before
  cases p with
  | none =>
    obtain ⟨blk, atB', param⟩ := defines
    obtain ⟨row', rowAt', params⟩ := edit.updated_row atB'
    exact ⟨b', none, ⟨row', rowAt', params ▸ param⟩, edit.pdom edit.start_kept (edit.image_start atB') canon dom⟩
  | some kd =>
    obtain ⟨blk, y, atB', atKd, vIn⟩ := defines
    have away : ¬ (b' = edit.block.val ∧ kd = edit.index.val) := by
      rintro ⟨rfl, rfl⟩
      rw [edit.oldAt] at atB'
      cases Option.some.inj atB'
      rw [edit.originalAt] at atKd
      cases Option.some.inj atKd
      obtain ⟨ids, callee, one, shape⟩ := edit.onlyResult
      rw [shape] at vIn
      simp [verifierDestinations, one] at vIn
      exact notTuple vIn
    have ySource := edit.source_at atKd away
    have yKept : KeptBy tuple y = true := by
      by_cases isGet : ∃ d i, y = .TupleGet d tuple i
      · obtain ⟨d, i, rfl⟩ := isGet
        simp only [verifierDestinations, List.mem_singleton] at vIn
        subst vIn
        exact (notDropped i ⟨blk, List.mem_of_getElem? atB', List.mem_of_getElem? atKd⟩).elim
      · unfold KeptBy
        split
        next d s i =>
          have different : s ≠ tuple := fun same => isGet ⟨d, i, by rw [same]⟩
          simp [different]
        next => rfl
    obtain ⟨row', y', rowAt', atY', substY⟩ := edit.kept_instr atB' ySource yKept
    obtain ⟨notD, img⟩ := edit.after_kept atB' ySource yKept
    exact ⟨b', some (keptBefore (KeptBy tuple) (edit.source b' blk) kd),
      ⟨row', y', rowAt', atY', (subst_shape substY).1 ▸ vIn⟩, edit.pdom notD img canon dom⟩

/-- **A dropped destination's result is defined by the redirected call,
whose site dominates every read of the destination.** -/
theorem CallEdit.pdef_before_result (unique : UniqueDefs edit.caller) (inScope : PScoped edit.caller)
    {u u' : Pos} (canon : edit.Canon u u') (reached : PReach edit.caller u) {v w : ssa.ValId} {i : U32}
    (dropped : Dropped edit.caller.blocks tuple v i) (atI : edit.results.val[i.val]? = some w)
    (before : PDefBefore edit.caller v u) : PDefBefore edit.updated w u' := by
  obtain ⟨rowG, memberG, getG⟩ := dropped
  obtain ⟨bg, atBg⟩ := List.getElem?_of_mem memberG
  obtain ⟨kg, atKg⟩ := List.getElem?_of_mem getG
  have definesG : Defines edit.caller v bg (some kg) := ⟨rowG, _, atBg, atKg, by simp [verifierDestinations]⟩
  obtain ⟨b', p, defines, dom⟩ := before
  obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique defines definesG
  subst sameB sameP
  have reachedG : PReach edit.caller (b', kg) := (reached.of_dom dom).pred
  obtain ⟨usG, listedG, valG⟩ := tuple_get_uses v tuple i
  obtain ⟨b'', p'', definesT, domT⟩ :=
    inScope b' rowG atBg kg _ usG atKg reachedG listedG tuple (by rw [valG]; simp)
  obtain ⟨sameB', sameP'⟩ := SinkLayout.Defines.unique unique definesT edit.defines_tuple
  subst sameB' sameP'
  have call : PDom edit.caller (edit.block.val, edit.index.val + 1) u := (dom_succ domT).trans dom
  obtain ⟨row', y', rowAt', atY', substY⟩ := edit.kept_instr edit.oldAt edit.source_call rfl
  obtain ⟨notD, img⟩ := edit.after_kept edit.oldAt edit.source_call rfl
  refine ⟨edit.block.val, some (keptBefore (KeptBy tuple) (edit.source edit.block.val edit.old) edit.index.val),
    ⟨row', y', rowAt', atY', ?_⟩, edit.pdom notD img canon call⟩
  rw [(subst_shape substY).1]
  exact List.mem_of_getElem? atI

/-- **A call edit keeps instruction reads in scope at positions.** -/
theorem CallEdit.pos_scoped (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller) (room : Room after)
    (recorded : Recorded edit.caller tuple arity) (inScope : PScoped edit.caller) : PScoped edit.updated := by
  intro b row at_ k' x' us' atK' reachedU listed v' member
  obtain ⟨original, x, k, originalAt, srcAt, kept, rfl, subst⟩ := edit.updated_instr at_ atK'
  have canon : edit.Canon (b, k) (b, keptBefore (KeptBy tuple) (edit.source b original) k) :=
    ⟨rfl, original, originalAt, .inl ⟨x, srcAt, kept, rfl⟩⟩
  have reached := edit.preach canon reachedU
  obtain ⟨xc, xcAt, relation⟩ := edit.caller_instr originalAt srcAt
  obtain ⟨us, listedX, listedXc, absent⟩ : ∃ us, opt.ir.instr_uses x (alloc.vec.Vec.new _) = ok us ∧
      opt.ir.instr_uses xc (alloc.vec.Vec.new _) = ok us ∧ tuple ∉ us.val := by
    rcases relation with rfl | ⟨rfl, rfl⟩
    · obtain ⟨us, listedC, absent⟩ := recorded.reads (List.mem_of_getElem? originalAt) (List.mem_of_getElem? xcAt) kept
      exact ⟨us, listedC, listedC, absent⟩
    · have callKept : KeptBy tuple edit.original = true := by
        obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
        rw [shape]
        rfl
      obtain ⟨us, listedC, absent⟩ := recorded.reads (List.mem_of_getElem? originalAt)
        (List.mem_of_getElem? xcAt) callKept
      exact ⟨us, by rw [edit.new_call_uses]; exact listedC, listedC, absent⟩
  have reads := inScope b original originalAt k xc us xcAt reached listedXc
  obtain ⟨us'', listed'', mapped⟩ := SubstReads.instr_subst_uses_reads subst us listedX
  rw [listed] at listed''
  cases Result.ok_injective listed''
  rw [mapped] at member
  obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp member
  have before := reads v vIn
  have notTuple : v ≠ tuple := fun same => absent (same ▸ vIn)
  rcases edit.lookup_cases unique below room v with ⟨fixed, notDropped⟩ | ⟨i, w, dropped, atI, lookupW⟩
  · rw [fixed]
    exact edit.pdef_before_kept canon notTuple notDropped before
  · rw [lookupW]
    exact edit.pdef_before_result unique inScope canon reached dropped atI before

/-- **A call edit keeps terminator reads in scope at positions.** -/
theorem CallEdit.pos_term_scoped (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller)
    (room : Room after) (recorded : Recorded edit.caller tuple arity) (inScope : PScoped edit.caller)
    (termScoped : PTermScoped edit.caller) : PTermScoped edit.updated := by
  intro b row at_ reachedU us' listed v' member
  obtain ⟨original, originalAt, _, term, lengthEq, _⟩ := edit.row_shape at_
  have canon : edit.Canon (b, original.instrs.val.length) (b, row.instrs.val.length) :=
    ⟨rfl, original, originalAt, .inr ⟨rfl, lengthEq.symm⟩⟩
  have reached := edit.preach canon reachedU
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
  rcases edit.lookup_cases unique below room v with ⟨fixed, notDropped⟩ | ⟨i, w, dropped, atI, lookupW⟩
  · rw [fixed]
    exact edit.pdef_before_kept canon notTuple notDropped before
  · rw [lookupW]
    exact edit.pdef_before_result unique inScope canon reached dropped atI before

end Edit

end BeamcProofs.Opt.Extracted.Sroa
