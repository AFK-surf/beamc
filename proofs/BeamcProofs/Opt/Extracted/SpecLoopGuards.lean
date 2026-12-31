import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (Blocks Values open_row written_row)

structure EntryGuard (fi ph index : Usize) (failure : ssa.BlockId) (before : ssa.SsaFunction)
    (known updated : opt.facts.Facts) (blocks : Blocks) (shadow : Values)
    (pairs beforePairs : alloc.vec.Vec (ssa.ValId × ssa.ValId)) where
  raw : ssa.ValId
  boxed : ssa.ValId
  inputFact : witness.ValFact
  fixRange : witness.ValFact
  narrowed : witness.ValFact
  readFact : opt.facts.Facts.val known fi (UScalar.cast .U32 index) = ok inputFact
  range : opt.facts.FIX_RANGE = ok fixRange
  meet : opt.facts.meet inputFact fixRange = ok narrowed
  withRaw : ssa.SsaFunction
  withBox : ssa.SsaFunction
  afterRaw : opt.facts.Facts
  allocateRaw : opt.rewrite.new_val before known fi .I64 narrowed = ok (raw, withRaw, afterRaw)
  allocateBox : opt.rewrite.new_val withRaw afterRaw fi .Term narrowed = ok (boxed, withBox, updated)
  original : ssa.SsaBlock
  code : Specret.Instructions
  readBlock : withBox.blocks.val[ph.val]? = some original
  written : blocks.val[ph.val]? = some { original with instrs := code }
  emitted : code.val = original.instrs.val ++
    [.UnboxI64 raw (UScalar.cast .U32 index) failure, .BoxI64 boxed raw]
  rawSlot : shadow.val[index.val]? = some raw
  boxedSlot : pairs.val = beforePairs.val ++ [(UScalar.cast .U32 index, boxed)]

set_option maxHeartbeats 1600000 in
/-- The checked preheader row narrows the fact and emits the failing unbox
and the shadow's boxed copy in that order. -/
theorem emit_entry_guard {f : ssa.SsaFunction} {fi ph nv i j : Usize}
    {body selected checked : opt.util.BitSet} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))} {kinds : alloc.vec.Vec opt.spec.Kind}
    {failure : ssa.BlockId} {known updated : opt.facts.Facts} {originalShadow shadow : Values}
    {originalPairs pairs : alloc.vec.Vec (ssa.ValId × ssa.ValId)}
    {id : ssa.FuncId} {modAtom funAtom : U32} {arity : U16} {conv : ssa.CallConv}
    {params rets types : alloc.vec.Vec ssa.ValType} {blocks : Blocks}
    (inside : i < nv) (guard : opt.util.BitSet.contains checked i = ok true)
    (run : opt.spec.spec_one_loop15.body fi body ph defs edges nv kinds selected checked failure known
      i f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      originalShadow originalPairs =
      ok (.cont (updated, j, id, modAtom, funAtom, arity, conv, params, rets, blocks, types, shadow, pairs))) :
    Nonempty (EntryGuard fi ph i failure f known updated blocks shadow pairs originalPairs) := by
  simp only [opt.spec.spec_one_loop15.body, inside, guard, lift, bind_ok, ↓reduceIte] at run
  obtain ⟨_, edit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  obtain ⟨input, inputRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨range, rangeRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨fact, meet, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨⟨raw, f₁, fx₁⟩, rawVal, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨⟨box, f₂, fx₂⟩, boxVal, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨⟨row, put⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨unboxed, unbox, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨⟨row₂, put₂⟩, opened₂, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨code, boxCode, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨⟨_, _⟩, slot, edit⟩ := (bind_eq_ok _ _ _).mp edit
  obtain ⟨_, pair, edit⟩ := (bind_eq_ok _ _ _).mp edit
  have rowEq : row₂ = {row with instrs := unboxed} :=
    Option.some.inj ((open_row opened₂).1.symm.trans (written_row opened))
  subst row₂
  cases Result.ok_injective edit
  refine ⟨⟨raw, box, input, range, fact, inputRead, rangeRead, meet, f₁, f₂, fx₁, rawVal, boxVal,
    row, code, (open_row opened).1, written_row opened₂, ?_, written_row slot, push_ok _ _ _ pair⟩⟩
  rw [push_ok _ _ _ boxCode]
  change unboxed.val ++ [.BoxI64 box raw] = _
  rw [push_ok _ _ _ unbox, List.append_assoc]
  rfl

end BeamcProofs.Opt.Extracted.SpecLoop
