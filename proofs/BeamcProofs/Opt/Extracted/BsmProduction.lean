import BeamcProofs.Opt.Extracted.BsmCandidate
import BeamcProofs.Opt.Extracted.BsmFeasibility
import BeamcProofs.Opt.Extracted.BsmEmission
import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Opt.FullPassSound.Gvn.Substitution

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize spec_iff_ok)
open Specret (open_row read_row)
open MergeBlocks (clone_vals)

structure Hoist (before after : ssa.SsaFunction) (facts next : opt.facts.Facts) (fi h : Usize) where
  block : ssa.SsaBlock
  atHeader : before.blocks.val[h.val]? = some block
  index : Usize
  selected : opt.bsm.header_start block.instrs.deref = ok (some index)
  dsts : Specret.Values
  args : Specret.Values
  result : ssa.ValId
  parameter : ssa.ValId
  fail : ssa.BlockId
  start : block.instrs.val[index.val]? = some (.Prim dsts .BsStartMatch args (some fail))
  dst : dsts.val[0]? = some result
  arg : args.val[0]? = some parameter
  position : Usize
  sourceSlot : opt.bsm.last_parameter block.params.deref parameter = ok position
  slotPresent : position ≠ core.num.Usize.MAX
  distinct : (UScalar.cast .Usize fail) ≠ h
  failureCheck : opt.bsm.fail_region_clean before (UScalar.cast .Usize fail) h block.params.deref = ok true
  marks : Contexts
  classification : opt.bsm.ctx_values before = ok marks
  edges : Predecessors
  predecessorScan : opt.rewrite.in_edges before = ok edges
  incoming : Incoming
  atIncoming : edges.val[h.val]? = some incoming
  hasIncoming : incoming.val ≠ []
  accepted : FeasibleIncoming before h position marks incoming
  noSideEntries : ∀ (b : Nat) row, before.blocks.val[b]? = some row → NoSideExit row h
  inserted : ssa.SsaFunction
  emitted : EdgeRewrites fi fail position marks incoming before facts incoming.val.length inserted next
  insertedHeader : ssa.SsaBlock
  beforeRemoval : inserted.blocks.val[h.val]? = some insertedHeader
  trimmed : Specret.Instructions
  removed : trimmed.val =
    (insertedHeader.instrs.val.zipIdx.filter (fun (_, i) => i != index.val)).map Prod.fst
  cleared : Specret.Blocks
  clearHeader : cleared = inserted.blocks.set h { insertedHeader with instrs := alloc.vec.Vec.new ssa.SsaInstr }
  emptyHeader : ssa.SsaBlock
  reopened : cleared.val[h.val]? = some emptyHeader
  substitution : Specret.Values
  identity : opt.rewrite.identity_subst inserted.val_types.len = ok substitution
  replaceResult : substitution.val[result.val]?.isSome = true
  prepared : ssa.SsaFunction
  preparedEq : prepared = { inserted with blocks := cleared.set h { emptyHeader with instrs := trimmed } }
  rest : Slice ssa.ValId
  substituted : opt.rewrite.apply_subst prepared
    (substitution.set (UScalar.cast .Usize result) parameter).slice = ok (after, rest)

theorem Hoist.substitution_slots {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h) :
    (edit.substitution.set (UScalar.cast .Usize edit.result) edit.parameter).val[edit.result.val]? =
      some edit.parameter ∧
    ∀ id replacement : ssa.ValId, id ≠ edit.result →
      (edit.substitution.set (UScalar.cast .Usize edit.result) edit.parameter).val[id.val]? =
        some replacement → replacement = id := by
  have inside : edit.result.val < edit.substitution.val.length := by
    have present := edit.replaceResult
    cases read : edit.substitution.val[edit.result.val]? with
    | none => simp [read] at present
    | some previous => exact (List.getElem?_eq_some_iff.mp read).1
  constructor
  · rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self inside]
  · intro id replacement different read
    rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne
      (fun same => different (UScalar.eq_of_val_eq same.symm))] at read
    exact FullPassSound.Gvn.production_initial_alias_lookup edit.identity read

/-- Every prepared row is rewritten with the same production-resolved
table, including the terminators that transmit the new cursor. -/
theorem Hoist.substituted_rows {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {fi h : Usize} (edit : Hoist before after facts next fi h) {i : Nat} {row : ssa.SsaBlock}
    (placed : edit.prepared.blocks.val[i]? = some row) :
    ∃ final, after.blocks.val[i]? = some final ∧ RewriteSubst.Block edit.rest row final :=
  (RewriteSubst.apply_subst_rows edit.substituted).2.2.2 i row placed

end BeamcProofs.Opt.Extracted.Bsm
