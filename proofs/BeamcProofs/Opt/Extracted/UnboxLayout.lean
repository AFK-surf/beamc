import BeamcProofs.Opt.Extracted.UnboxRewrite
import BeamcProofs.Opt.Extracted.UnboxEdges

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok)
open Specret (Blocks Instructions read_row open_row written_row)
open MergeBlocks (clone_vals)

structure BlockRewrite (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet) (shadow : Specret.Values)
    (old new : ssa.SsaBlock) where
  boxes : Instructions
  parameters : Parameters n kinds cf shadow old.params old.params.val.length new.params.val boxes.val
  code : InstructionsRewritten n kinds cf shadow old.instrs boxes.val old.instrs.val.length new.instrs.val
  label : new.id = old.id
  term : new.term = old.term

set_option maxHeartbeats 850000 in
private theorem block_row {n i j bound : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {shadow : Specret.Values}
    {before after : Blocks} {count count' : U32}
    (run : opt.unbox.unbox_floats_loop2.body n kinds cf shadow bound before count i = ok (.cont (after, count', j))) :
    j.val = i.val + 1 ∧ ∃ old new, before.val[i.val]? = some old ∧
      Nonempty (BlockRewrite n kinds cf shadow old new) ∧ after.val = before.val.set i.val new := by
  simp only [opt.unbox.unbox_floats_loop2.body, core.mem.replace, clone_vals, bind_ok] at run
  split at run
  · obtain ⟨⟨old, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cleared, read, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := Option.some.inj ((read_row read).symm.trans (written_row opened))
    subst cleared
    obtain ⟨⟨_, boxes, params⟩, picked, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨row, _⟩, opened₂, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := Option.some.inj ((open_row opened₂).1.symm.trans (written_row opened))
    subst row
    obtain ⟨code, rewritten, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨row, _⟩, opened₃, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := Option.some.inj ((open_row opened₃).1.symm.trans (written_row opened₂))
    subst row
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    have original := (open_row opened).1
    refine ⟨add1_ok _ _ inc, old, {old with params := params, instrs := code}, original,
      ⟨⟨boxes, rewrite_parameters picked, rewrite_instructions rewritten, rfl, rfl⟩⟩, ?_⟩
    obtain ⟨_, rfl⟩ := open_row opened
    obtain ⟨_, rfl⟩ := open_row opened₂
    obtain ⟨_, rfl⟩ := open_row opened₃
    simp only [alloc.vec.Vec.set_val_eq, List.set_set]
  · cases Result.ok_injective run

structure TerminatorRewrite (masks : Masks) (shadow : Specret.Values) (old new : ssa.SsaBlock) where
  arms : alloc.vec.Vec (U32 × ssa.BlockId)
  listed : opt.ir.term_arms old.term (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arms
  edits : Arms masks.deref shadow.deref arms old.term arms.val.length new.term
  params : new.params = old.params
  code : new.instrs = old.instrs
  label : new.id = old.id

private theorem term_row {i j bound : Usize} {masks : Masks} {shadow : Specret.Values} {before after : Blocks}
    (run : opt.unbox.unbox_floats_loop5.body shadow bound masks before i = ok (.cont (after, j))) :
    j.val = i.val + 1 ∧ ∃ old new, before.val[i.val]? = some old ∧
      Nonempty (TerminatorRewrite masks shadow old new) ∧ after.val = before.val.set i.val new := by
  simp only [opt.unbox.unbox_floats_loop5.body] at run
  split at run
  · obtain ⟨⟨old, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨term, remapped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨arms, listed, edits⟩ := remap_terminator remapped
    refine ⟨add1_ok _ _ inc, old, {old with term}, (open_row opened).1, ⟨⟨arms, listed, edits, rfl, rfl, rfl⟩⟩, ?_⟩
    obtain ⟨_, rfl⟩ := open_row opened
    exact alloc.vec.Vec.set_val_eq _ _ _
  · cases Result.ok_injective run

/-- The two sweeps replace one block at a time and leave the other rows
untouched. Their intermediate tables retain the original block indices. -/
inductive Sweep (edit : ssa.SsaBlock → ssa.SsaBlock → Prop) (source : Blocks) :
    Nat → List ssa.SsaBlock → Prop where
  | initial : Sweep edit source 0 source.val
  | advance {i rows old new} : Sweep edit source i rows → rows[i]? = some old →
      edit old new → Sweep edit source (i + 1) (rows.set i new)

theorem Sweep.at_row {edit : ssa.SsaBlock → ssa.SsaBlock → Prop} {source : Blocks}
    {n : Nat} {rows : List ssa.SsaBlock} (sweep : Sweep edit source n rows) :
    ∀ i, if i < n then ∃ old new, source.val[i]? = some old ∧ rows[i]? = some new ∧ edit old new
         else rows[i]? = source.val[i]? := by
  induction sweep with
  | initial => simp
  | @advance n rows old new _ read changed prior =>
    intro i
    by_cases earlier : i < n
    · have preceding := prior i
      rw [ite_eq_left earlier] at preceding
      obtain ⟨initial, middle, original, atMiddle, edited⟩ := preceding
      rw [ite_eq_left (by omega : i < n + 1), List.getElem?_set_ne (by omega : n ≠ i)]
      exact ⟨initial, middle, original, atMiddle, edited⟩
    · by_cases same : i = n
      · subst i
        have original := prior n
        rw [ite_eq_right (Nat.lt_irrefl _)] at original
        rw [ite_eq_left (Nat.lt_succ_self _), List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
        exact ⟨old, new, original.symm.trans read, rfl, changed⟩
      · rw [ite_eq_right (by omega : ¬ i < n + 1), List.getElem?_set_ne (Ne.symm same)]
        simpa only [ite_eq_right earlier] using prior i

theorem rewrite_block_sweep {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet} {shadow : Specret.Values}
    {before after : Blocks} {count : U32}
    (run : opt.unbox.unbox_floats_loop2 n kinds cf shadow before 0#u32 before.len 0#usize = ok (after, count)) :
    Sweep (fun old new => Nonempty (BlockRewrite n kinds cf shadow old new)) before before.val.length after.val := by
  let edited := fun old new => Nonempty (BlockRewrite n kinds cf shadow old new)
  unfold opt.unbox.unbox_floats_loop2 at run
  refine loop_partial _ (fun (rows, _, i) => i.val ≤ before.val.length ∧ Sweep edited before i.val rows.val)
    (fun (rows, _) => Sweep edited before before.val.length rows.val) ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨rows, num, i⟩ ⟨within, prior⟩
  constructor
  · rintro ⟨out, result⟩ stop
    simp only [opt.unbox.unbox_floats_loop2.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = before.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨out, result, j⟩ step
    obtain ⟨inc, _, _, read, changed, written⟩ := block_row step
    have inside : i.val < before.val.length := by
      by_contra! outside
      have stop : ¬ i < before.len := by simpa using outside
      simp [opt.unbox.unbox_floats_loop2.body, stop] at step
    refine ⟨by omega, ?_⟩
    rw [inc, written]
    exact .advance prior read changed

theorem terminator_sweep {bound : Usize} {masks : Masks} {shadow : Specret.Values} {before after : Blocks}
    (run : opt.unbox.unbox_floats_loop5 shadow before bound 0#usize masks = ok after) :
    Sweep (fun old new => Nonempty (TerminatorRewrite masks shadow old new)) before bound.val after.val := by
  let edited := fun old new => Nonempty (TerminatorRewrite masks shadow old new)
  unfold opt.unbox.unbox_floats_loop5 at run
  refine loop_partial _ (fun (rows, i) => i.val ≤ bound.val ∧ Sweep edited before i.val rows.val)
    (fun rows => Sweep edited before bound.val rows.val) ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨rows, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.unbox_floats_loop5.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = bound.val := le_antisymm within (Nat.le_of_not_gt outside)
      exact complete ▸ prior
  · rintro ⟨out, j⟩ step
    obtain ⟨inc, _, _, read, changed, written⟩ := term_row step
    have inside : i.val < bound.val := by
      by_contra! outside
      have stop : ¬ i < bound := by simpa using outside
      simp [opt.unbox.unbox_floats_loop5.body, stop] at step
    refine ⟨by omega, ?_⟩
    rw [inc, written]
    exact .advance prior read changed

/-- Retrieve the code and edge edits for the same final block directly
from the full production run. -/
theorem Rewrite.block_layout {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : Rewrite p q fi facts next count) {i : Nat} (inside : i < edit.grown.blocks.val.length) :
    ∃ original middle final,
      edit.grown.blocks.val[i]? = some original ∧ edit.rewritten.val[i]? = some middle ∧
      edit.remapped.val[i]? = some final ∧
      Nonempty (BlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow original middle) ∧
      Nonempty (TerminatorRewrite edit.masks edit.shadow middle final) := by
  have rows := (rewrite_block_sweep edit.blocks).at_row i
  have terms := (terminator_sweep edit.edges).at_row i
  rw [alloc.vec.Vec.len_val, ite_eq_left inside] at terms
  rw [ite_eq_left inside] at rows
  obtain ⟨original, middle, first, current, rewritten⟩ := rows
  obtain ⟨prior, final, before, installed, remapped⟩ := terms
  cases Option.some.inj (before.symm.trans current)
  exact ⟨original, middle, final, first, current, installed, rewritten, remapped⟩

end BeamcProofs.Opt.Extracted.Unbox
