import BeamcProofs.Opt.Extracted.SroaReturns

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok sidx_ok)
open Specret (read_row)

/-- A negative production membership scan rules out every row of its input. -/
theorem contains_false {values : Slice ssa.ValId} {t : ssa.ValId}
    (run : opt.sroa.contains values t = ok false) : t ∉ values.val := by
  unfold opt.sroa.contains opt.sroa.contains_loop at run
  refine loop_partial _
    (fun (i, found) => i.val ≤ values.val.length ∧
      (found = false → ∀ j, j < i.val → values.val[j]? ≠ some t))
    (fun found => found = false → t ∉ values.val) ?_ _ ?_ _ run rfl
  · rintro ⟨i, found⟩ ⟨bound, prior⟩
    constructor
    · intro final stop
      simp only [opt.sroa.contains_loop.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i past
        cases Result.ok_injective stop
        intro absent member
        obtain ⟨j, row⟩ := List.mem_iff_getElem?.mp member
        have inside := (List.getElem?_eq_some_iff.mp row).1
        have atEnd : i.val = values.val.length := by scalar_tac
        exact prior absent j (by omega) row
    · rintro ⟨j, later⟩ advance
      simp only [opt.sroa.contains_loop.body] at advance
      split at advance
      · obtain ⟨value, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨same, tested, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨found', changed, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, increment, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        have inc := add1_ok _ _ increment
        obtain ⟨inSlice, actual⟩ := sidx_ok _ _ _ read
        have atValue := (List.getElem?_eq_getElem inSlice).trans (congrArg some actual.symm)
        refine ⟨by omega, ?_⟩
        intro absent k earlier atInput
        subst later
        cases same with
        | true => simp at changed
        | false =>
          have notEqual : value ≠ t := by
            simpa [ssa.ValId.Insts.CoreCmpPartialEqValId.eq] using tested
          have unmodified : found = false := Result.ok_injective changed
          by_cases scanned : k < i.val
          · exact prior unmodified k scanned atInput
          · have eq : k = i.val := by omega
            subst k
            exact notEqual (Option.some.inj (atValue.symm.trans atInput))
      · cases Result.ok_injective advance
  · refine ⟨by scalar_tac, ?_⟩
    intro _ j impossible
    scalar_tac

/-- The production use scan treats only in-range projections specially.
Every other instruction is checked using the extracted operand collector. -/
def AllowedTupleUse (t : ssa.ValId) (arity : U32) (instr : ssa.SsaInstr) : Prop :=
  match instr with
  | .TupleGet _ src index => src = t → index.val < arity.val
  | _ => ∃ initial collected : alloc.vec.Vec ssa.ValId,
    initial.val = [] ∧ opt.ir.instr_uses instr initial = ok collected ∧ t ∉ collected.val

private theorem empty_resize {ids zero : alloc.vec.Vec ssa.ValId}
    (run : alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone ids 0#usize 0#u32 = ok zero) :
    zero.val = [] := by
  have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone ids 0#usize 0#u32 rfl
  rw [run] at spec
  simpa [List.resize] using (WP.spec_ok zero).mp spec

set_option maxHeartbeats 600000 in
/-- A successful instruction check either bounds the selected projection
or certifies that this row's production operand list omits the tuple. -/
theorem allowed_use {instr : ssa.SsaInstr} {t : ssa.ValId} {arity : U32}
    {scratch updated : alloc.vec.Vec ssa.ValId}
    (run : opt.sroa.allows_tuple_get instr t arity scratch = ok (true, updated)) :
    AllowedTupleUse t arity instr := by
  cases instr
  case TupleGet dst src index =>
    intro eq
    subst src
    simp [opt.sroa.allows_tuple_get, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, ssa.ValId.Insts.CoreCmpPartialEqValId.eq] at run
    scalar_tac
  all_goals
    simp only [opt.sroa.allows_tuple_get] at run
    obtain ⟨empty, resized, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨collected, instructions, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨present, inspected, run⟩ := (bind_eq_ok _ _ _).mp run
    have absent : present = false := by cases present <;> simp_all
    have noUse := contains_false (values := collected.deref) (absent ▸ inspected)
    exact ⟨empty, collected, empty_resize resized, instructions,
      by simpa only [BeamcProofs.Ssa.deref_val] using noUse⟩

private theorem allowed_instruction_prefix {block : ssa.SsaBlock} {t : ssa.ValId} {arity : U32}
    {scratch updated : alloc.vec.Vec ssa.ValId} {term : ssa.SsaTerm} {valid : Bool}
    (run : opt.sroa.block_allows_tuple_gets_loop block t arity scratch true 0#usize = ok (term, updated, valid)) :
    term = block.term ∧ (valid = true → ∀ instr ∈ block.instrs.val, AllowedTupleUse t arity instr) := by
  unfold opt.sroa.block_allows_tuple_gets_loop at run
  refine loop_partial _ (fun (_, good, i) => i.val ≤ block.instrs.val.length ∧
    (good = true → ∀ j instr, j < i.val → block.instrs.val[j]? = some instr → AllowedTupleUse t arity instr))
    (fun (term, _, good) => term = block.term ∧ (good = true → ∀ instr ∈ block.instrs.val, AllowedTupleUse t arity instr))
    ?_ _ ?_ _ run
  · rintro ⟨uses, good, i⟩ ⟨within, prior⟩
    constructor
    · intro result stop
      simp only [opt.sroa.block_allows_tuple_gets_loop.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i beyond
        cases Result.ok_injective stop
        refine ⟨rfl, ?_⟩
        intro pass instr member
        obtain ⟨j, row⟩ := List.mem_iff_getElem?.mp member
        have inside := (List.getElem?_eq_some_iff.mp row).1
        have endIndex : i.val = block.instrs.val.length := by scalar_tac
        exact prior pass j instr (by omega) row
    · rintro ⟨uses', good', j⟩ advance
      simp only [opt.sroa.block_allows_tuple_gets_loop.body] at advance
      split at advance
      · obtain ⟨instr, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨pass, use⟩, checked, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, inc, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        have inc := add1_ok _ _ inc
        have row := read_row read
        have inside := (List.getElem?_eq_some_iff.mp row).1
        refine ⟨by omega, ?_⟩
        intro allGood k line before atK
        obtain ⟨oldGood, actual⟩ := Bool.and_eq_true_iff.mp allGood
        by_cases earlier : k < i.val
        · exact prior oldGood k line earlier atK
        · have eq : k = i.val := by omega
          subst k
          rw [row] at atK
          cases atK
          exact allowed_use (by simpa [actual] using checked)
      · cases Result.ok_injective advance
  · refine ⟨by scalar_tac, ?_⟩
    intro _ j _ below
    scalar_tac

/-- Production checks every instruction and also the terminator uses of a
block. The latter must omit the tuple entirely. -/
structure BlockTupleUses (block : ssa.SsaBlock) (t : ssa.ValId) (arity : U32) : Prop where
  instructions : ∀ instr ∈ block.instrs.val, AllowedTupleUse t arity instr
  terminator : ∃ initial collected : alloc.vec.Vec ssa.ValId,
    initial.val = [] ∧ opt.ir.term_uses block.term initial = ok collected ∧ t ∉ collected.val

theorem block_uses {block : ssa.SsaBlock} {t : ssa.ValId} {arity : U32}
    {scratch updated : alloc.vec.Vec ssa.ValId}
    (run : opt.sroa.block_allows_tuple_gets block t arity scratch = ok (true, updated)) :
    BlockTupleUses block t arity := by
  simp only [opt.sroa.block_allows_tuple_gets] at run
  obtain ⟨⟨term, _, valid⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨empty, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨used, collected, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨present, searched, run⟩ := (bind_eq_ok _ _ _).mp run
  have pass := (Prod.mk.inj (Result.ok_injective run)).1
  have validInstructions : valid = true := (Bool.and_eq_true_iff.mp pass).1
  have absent : present = false := by cases present <;> simp_all
  obtain ⟨rfl, proof⟩ := allowed_instruction_prefix scanned
  have noUse := contains_false (values := used.deref) (absent ▸ searched)
  exact ⟨proof validInstructions, empty, used, empty_resize resized, collected,
    by simpa only [BeamcProofs.Ssa.deref_val] using noUse⟩

/-- Successful production `only_tuple_gets` is a whole-function certificate
that no other operand occurrence depends on the returned tuple. -/
theorem only_tuple_gets_sound {f : ssa.SsaFunction} {t : ssa.ValId} {arity : U32}
    (run : opt.sroa.only_tuple_gets f t arity = ok true) :
    ∀ row ∈ f.blocks.val, BlockTupleUses row t arity := by
  unfold opt.sroa.only_tuple_gets opt.sroa.only_tuple_gets_loop at run
  refine loop_partial _ (fun (good, _, i) => i.val ≤ f.blocks.val.length ∧
    (good = true → ∀ j row, j < i.val → f.blocks.val[j]? = some row → BlockTupleUses row t arity))
    (fun good => good = true → ∀ row ∈ f.blocks.val, BlockTupleUses row t arity) ?_ _ ?_ _ run rfl
  · rintro ⟨good, scratch, i⟩ ⟨within, prior⟩
    constructor
    · intro result stop
      simp only [opt.sroa.only_tuple_gets_loop.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i beyond
        cases Result.ok_injective stop
        intro pass row member
        obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp member
        have bound := (List.getElem?_eq_some_iff.mp atJ).1
        have endIndex : i.val = f.blocks.val.length := by scalar_tac
        exact prior pass j row (by omega) atJ
    · rintro ⟨valid, scratch', j⟩ step
      simp only [opt.sroa.only_tuple_gets_loop.body] at step
      split at step
      · obtain ⟨row, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨pass, _⟩, checked, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have advance := add1_ok _ _ advance
        have lookup := read_row read
        have bound := (List.getElem?_eq_some_iff.mp lookup).1
        refine ⟨by omega, ?_⟩
        intro same k candidate before atK
        obtain ⟨priorOK, rowOK⟩ := Bool.and_eq_true_iff.mp same
        by_cases earlier : k < i.val
        · exact prior priorOK k candidate earlier atK
        · have eq : k = i.val := by omega
          subst k
          rw [lookup] at atK
          cases atK
          exact block_uses (by simpa [rowOK] using checked)
      · cases Result.ok_injective step
  · refine ⟨by scalar_tac, ?_⟩
    intro _ j _ below
    scalar_tac

end BeamcProofs.Opt.Extracted.Sroa
