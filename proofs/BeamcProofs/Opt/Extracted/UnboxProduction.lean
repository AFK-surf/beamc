import BeamcProofs.Opt.Extracted.Unbox
import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Specret (Functions Values Blocks read_row open_row written_row)

abbrev Kinds := alloc.vec.Vec opt.unbox.FKind
abbrev Masks := alloc.vec.Vec (alloc.vec.Vec Bool)

/-- A successful nontrivial pass records each production stage in order.
The shadow allocation updates facts before any parameter or edge edit. -/
structure Rewrite (before after : ssa.SsaProgram) (fi : Usize) (facts updated : opt.facts.Facts) (count : U32) where
  original : ssa.SsaFunction
  originalAt : before.functions.val[fi.val]? = some original
  defs : alloc.vec.Vec opt.cfg.DefSite
  definitions : opt.cfg.def_sites original = ok defs
  kinds : Kinds
  certain : opt.util.BitSet
  classified : opt.unbox.float_kinds original before.literals.deref = ok (kinds, certain)
  selected : opt.unbox.unbox_floats_loop0 original.val_types.len kinds certain false 0#usize = ok true
  seeds : Values
  initialized : alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone (alloc.vec.Vec.new ssa.ValId)
    original.val_types.len core.num.U32.MAX = ok seeds
  allocated : Functions
  shadow : Values
  shadows : opt.unbox.unbox_floats_loop1 before.functions fi facts original.val_types.len kinds certain 0#usize
    seeds = ok (allocated, updated, shadow)
  grown : ssa.SsaFunction
  grownAt : allocated.val[fi.val]? = some grown
  rewritten : Blocks
  blocks : opt.unbox.unbox_floats_loop2 original.val_types.len kinds certain shadow grown.blocks 0#u32
    grown.blocks.len 0#usize = ok (rewritten, count)
  blankMasks : Masks
  clearMasks : opt.unbox.unbox_floats_loop3 rewritten grown.blocks.len 0#usize
    (alloc.vec.Vec.with_capacity (alloc.vec.Vec Bool) grown.blocks.len) = ok blankMasks
  masks : Masks
  selectMasks : opt.unbox.unbox_floats_loop4 original.val_types.len defs kinds certain 0#usize blankMasks = ok masks
  remapped : Blocks
  edges : opt.unbox.unbox_floats_loop5 shadow rewritten grown.blocks.len 0#usize masks = ok remapped
  installed : after.functions.val = allocated.val.set fi.val { grown with blocks := remapped }
  installedAt : after.functions.val[fi.val]? = some { grown with blocks := remapped }
  tables : after = { before with functions := after.functions }

set_option maxHeartbeats 700000 in
theorem production {before after : ssa.SsaProgram} {fi : Usize} {facts updated : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_floats before fi facts = ok (count, after, updated)) :
    (count = 0#u32 ∧ after = before ∧ updated = facts) ∨ Nonempty (Rewrite before after fi facts updated count) := by
  simp only [opt.unbox.unbox_floats] at run
  obtain ⟨original, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨defs, definitions, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨kinds, cf⟩, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨selected, interesting, run⟩ := (bind_eq_ok _ _ _).mp run
  cases selected <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  · cases Result.ok_injective run
    exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨seeds, initialized, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨allocated, _, shadow⟩, shadows, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨grown, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨rewritten, _⟩, blocks, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨blankMasks, clearMasks, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨masks, selectMasks, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨remapped, edges, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine .inr ⟨{
      original, originalAt := read_row read, defs, definitions, kinds, certain := cf,
      classified, selected := interesting, seeds, initialized, allocated, shadow, shadows, grown,
      grownAt := (open_row opened).1, rewritten, blocks, blankMasks, clearMasks, masks, selectMasks,
      remapped, edges, installed := ?_, installedAt := written_row opened, tables := rfl }⟩
    obtain ⟨_, rfl⟩ := open_row opened
    exact alloc.vec.Vec.set_val_eq _ _ _

end BeamcProofs.Opt.Extracted.Unbox
