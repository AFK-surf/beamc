import BeamcProofs.Opt.Extracted.SpecretLayout

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (Instructions Values read_row)
open MergeBlocks (clone_instr)

def arithmeticRow (op : U8) (dst lhs rhs : ssa.ValId) (failure : Option ssa.BlockId) : ssa.SsaInstr :=
  if op = 0#u8 then .Add dst lhs rhs failure
  else if op = 1#u8 then .Sub dst lhs rhs failure
  else .Mul dst lhs rhs failure

/-- An admitted arithmetic row uses the selected shadows, checks overflow
when the facts do not rule it out, and reboxes its
result into the old destination slot. -/
structure ArithmeticEdit (fi : Usize) (facts : opt.facts.Facts) (shadow : Values) (deopt : ssa.BlockId)
    (op : U8) (boxed left right : ssa.ValId) (before after : Instructions) where
  raw : ssa.ValId
  lhs : ssa.ValId
  rhs : ssa.ValId
  destination : shadow.val[(UScalar.cast .Usize boxed).val]? = some raw
  sourceLeft : shadow.val[(UScalar.cast .Usize left).val]? = some lhs
  sourceRight : shadow.val[(UScalar.cast .Usize right).val]? = some rhs
  proven : Bool
  checkedFacts : opt.spec.proven facts fi op left right = ok proven
  emitted : after.val = before.val ++
    [arithmeticRow op raw lhs rhs (if proven then none else some deopt), .BoxI64 boxed raw]

set_option maxHeartbeats 1200000 in
theorem emit_arithmetic {fi i j : Usize} {facts facts' : opt.facts.Facts} {fn fn' : ssa.SsaFunction}
    {kinds : alloc.vec.Vec opt.spec.Kind}
    {speculated : opt.util.BitSet} {shadow subst : Values} {deopt : ssa.BlockId} {input before after : Instructions}
    {instr : ssa.SsaInstr} {defs : Values} {op : U8} {boxed lhs rhs : ssa.ValId}
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) input i = ok instr)
    (defined : opt.ir.instr_defs instr (alloc.vec.Vec.new ssa.ValId) = ok defs)
    (singleton : defs.val = [boxed])
    (member : opt.util.BitSet.contains speculated (UScalar.cast .Usize boxed) = ok true)
    (classified : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.spec.Kind) kinds
      (UScalar.cast .Usize boxed) = ok (.Arith op lhs rhs))
    (run : opt.spec.spec_one_loop18_loop1.body fi kinds speculated shadow deopt subst input facts fn before i =
      ok (.cont (facts', fn', after, j))) : Nonempty (ArithmeticEdit fi facts shadow deopt op boxed lhs rhs before after) := by
  have size : defs.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [singleton]
  have selected : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) defs 0#usize =
      ok boxed := by
    simp [alloc.vec.Vec.index_usize, singleton]
  simp only [opt.spec.spec_one_loop18_loop1.body, row, clone_instr, bind_ok, lift, defined, size, selected,
    member, classified, ↓reduceIte] at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, finalized, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨sl, leftRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨sr, rightRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨safe, checked, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨exit, exitRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
    have exitShape : exit = if safe then none else some deopt := by
      cases safe <;> exact (Result.ok_injective exitRead).symm
    have complete {out : Instructions} {raw : ssa.ValId} {checkedCode : ssa.SsaInstr}
        (dstRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) shadow
          (UScalar.cast .Usize boxed) = ok raw)
        (arithmetic : alloc.vec.Vec.push before checkedCode = ok out)
        {boxedOut : Instructions} (reboxed : alloc.vec.Vec.push out (.BoxI64 boxed raw) = ok boxedOut)
        (finalRow : boxedOut = after)
        (shape : checkedCode = arithmeticRow op raw sl sr (if safe then none else some deopt)) :
        Nonempty (ArithmeticEdit fi facts shadow deopt op boxed lhs rhs before after) := by
      subst boxedOut
      refine ⟨⟨raw, sl, sr, read_row dstRead, read_row leftRead, read_row rightRead, safe, checked, ?_⟩⟩
      rw [push_ok _ _ _ reboxed, push_ok _ _ _ arithmetic, shape, List.append_assoc]
      rfl
    split at edit
    · rename_i add
      obtain ⟨_, dstRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, arithmetic, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, boxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact complete dstRead arithmetic boxed (Result.ok_injective finalized)
        (by simp [arithmeticRow, add, exitShape])
    · rename_i noAdd
      split at edit
      · rename_i sub
        obtain ⟨_, dstRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, arithmetic, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, boxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases Result.ok_injective edit
        exact complete dstRead arithmetic boxed (Result.ok_injective finalized)
          (by simp [arithmeticRow, sub, exitShape])
      · rename_i noSub
        obtain ⟨_, dstRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, arithmetic, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, boxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases Result.ok_injective edit
        exact complete dstRead arithmetic boxed (Result.ok_injective finalized)
          (by simp [arithmeticRow, noAdd, noSub, exitShape])
  · cases Result.ok_injective run

set_option maxHeartbeats 1200000 in
/-- A fact-classified fixnum producer still executes its original row
with substituted operands. Its extra unbox has the same deopt target as
the checked arithmetic in the fast loop. -/
theorem emit_fixed {fi i j : Usize} {facts facts' : opt.facts.Facts} {fn fn' : ssa.SsaFunction}
    {kinds : alloc.vec.Vec opt.spec.Kind}
    {speculated : opt.util.BitSet} {shadow subst : Values} {deopt : ssa.BlockId} {input before after : Instructions}
    {instr : ssa.SsaInstr} {defs : Values} {boxed : ssa.ValId}
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) input i = ok instr)
    (defined : opt.ir.instr_defs instr (alloc.vec.Vec.new ssa.ValId) = ok defs)
    (singleton : defs.val = [boxed])
    (member : opt.util.BitSet.contains speculated (UScalar.cast .Usize boxed) = ok true)
    (classified : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt.spec.Kind) kinds
      (UScalar.cast .Usize boxed) = ok .Fix)
    (run : opt.spec.spec_one_loop18_loop1.body fi kinds speculated shadow deopt subst input facts fn before i =
      ok (.cont (facts', fn', after, j))) :
    ∃ copied raw, opt.ir.instr_subst_uses instr subst.deref = ok copied ∧
      shadow.val[(UScalar.cast .Usize boxed).val]? = some raw ∧
      after.val = before.val ++ [copied, .UnboxI64 raw boxed deopt] := by
  have size : defs.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [singleton]
  have selected : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) defs 0#usize =
      ok boxed := by
    simp [alloc.vec.Vec.index_usize, singleton]
  simp only [opt.spec.spec_one_loop18_loop1.body, row, clone_instr, bind_ok, lift, defined, size, selected,
    member, classified, ↓reduceIte] at run
  split at run
  · obtain ⟨copied, substituted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _, _, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, finalized, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨_, original, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨raw, read, edit⟩ := (bind_eq_ok _ _ _).mp edit
    obtain ⟨_, added, edit⟩ := (bind_eq_ok _ _ _).mp edit
    cases Result.ok_injective edit
    cases Result.ok_injective finalized
    refine ⟨copied, raw, substituted, read_row read, ?_⟩
    rw [push_ok _ _ _ added, push_ok _ _ _ original, List.append_assoc]
    rfl
  · cases Result.ok_injective run

/-- The fast rewrite copies the actual reduction check, including its
requested charge. The generic clone also leaves it unchanged on remapping. -/
theorem emit_reds_check {fi i j : Usize} {facts facts' : opt.facts.Facts} {fn fn' : ssa.SsaFunction}
    {kinds : alloc.vec.Vec opt.spec.Kind}
    {speculated : opt.util.BitSet} {shadow subst : Values} {deopt : ssa.BlockId} {input before after : Instructions}
    {count : U32}
    (row : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) input i = ok (.RedsCheck count))
    (run : opt.spec.spec_one_loop18_loop1.body fi kinds speculated shadow deopt subst input facts fn before i =
      ok (.cont (facts', fn', after, j))) : after.val = before.val ++ [.RedsCheck count] := by
  have size : (alloc.vec.Vec.new ssa.ValId).len ≠ 1#usize := by decide
  simp only [opt.spec.spec_one_loop18_loop1.body, row, clone_instr, opt.ir.instr_subst_uses,
    opt.ir.instr_defs, opt.spec.rewrite_spec_cmp, bind_ok, size, ↓reduceIte] at run
  split at run
  · obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact push_ok _ _ _ pushed
  · cases Result.ok_injective run

theorem remap_reds_check (map : Slice U32) (count : U32) :
    opt.ir.instr_remap_blocks (.RedsCheck count) map = ok (.RedsCheck count) := by
  simp only [opt.ir.instr_remap_blocks, opt.ir.instr_side_exit, bind_ok]

inductive FastParameter (selected : opt.util.BitSet) (shadow : Values) (original : ssa.ValId) :
    ssa.ValId → List ssa.SsaInstr → Prop where
  | keep : opt.util.BitSet.contains selected (UScalar.cast .Usize original) = ok false →
      FastParameter selected shadow original original []
  | convert {raw : ssa.ValId} :
      opt.util.BitSet.contains selected (UScalar.cast .Usize original) = ok true →
      shadow.val[(UScalar.cast .Usize original).val]? = some raw →
      FastParameter selected shadow original raw [.BoxI64 original raw]

inductive FastParameters (selected : opt.util.BitSet) (shadow original : Values) :
    Nat → List ssa.ValId → List ssa.SsaInstr → Prop where
  | initial : FastParameters selected shadow original 0 [] []
  | append {i raw old code params emitted} : FastParameters selected shadow original i params code →
      original.val[i]? = some old → FastParameter selected shadow old raw emitted →
      FastParameters selected shadow original (i + 1) (params ++ [raw]) (code ++ emitted)

private theorem fast_parameter {selected : opt.util.BitSet} {shadow params before after : Values}
    {i j : Usize} {code code' : Instructions}
    (run : opt.spec.spec_one_loop18_loop0.body selected shadow params i code before = ok (.cont (j, code', after))) :
    j.val = i.val + 1 ∧ ∃ old raw emitted, params.val[i.val]? = some old ∧
      FastParameter selected shadow old raw emitted ∧ after.val = before.val ++ [raw] ∧ code'.val = code.val ++ emitted := by
  simp only [opt.spec.spec_one_loop18_loop0.body, lift, bind_ok] at run
  split at run
  · obtain ⟨old, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨specialized, member, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, next, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ next, old, ?_⟩
    cases specialized <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
    · obtain ⟨_, pushed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact ⟨old, [], read_row read, .keep member, push_ok _ _ _ pushed, (List.append_nil _).symm⟩
    · obtain ⟨raw, shadowRead, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, pushed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      obtain ⟨_, boxed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      cases Result.ok_injective edit
      exact ⟨raw, _, read_row read, .convert member (read_row shadowRead),
        push_ok _ _ _ pushed, push_ok _ _ _ boxed⟩
  · cases Result.ok_injective run

/-- The fast block takes raw shadows for exactly the selected parameters.
The new prefix reboxes them into their original destinations before any
of the old block instructions or exit operands use those destinations. -/
theorem fast_parameters {selected : opt.util.BitSet} {shadow old params : Values} {code : Instructions}
    {capacity : Usize} {i : Usize}
    (run : opt.spec.spec_one_loop18_loop0 selected 0#usize shadow
      (alloc.vec.Vec.with_capacity ssa.SsaInstr capacity) old (alloc.vec.Vec.with_capacity ssa.ValId old.len) =
      ok (i, code, params)) :
    FastParameters selected shadow old old.val.length params.val code.val := by
  unfold opt.spec.spec_one_loop18_loop0 at run
  refine loop_partial _ (fun (index, code, params) => index.val ≤ old.val.length ∧
      FastParameters selected shadow old index.val params.val code.val)
    (fun (_, code, params) => FastParameters selected shadow old old.val.length params.val code.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨index, code, params⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.spec.spec_one_loop18_loop0.body, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have completed : index.val = old.val.length := le_antisymm within (by simpa using outside)
      exact completed ▸ prior
  · rintro ⟨next, code', params'⟩ step
    obtain ⟨moved, _, _, _, read, chosen, written, emitted⟩ := fast_parameter step
    have inside : index.val < old.val.length := by
      by_contra! outside
      have stop : ¬ index < old.len := by simpa using outside
      simp [opt.spec.spec_one_loop18_loop0.body, stop] at step
    refine ⟨by omega, ?_⟩
    rw [moved, written, emitted]
    exact .append prior read chosen

end BeamcProofs.Opt.Extracted.SpecLoop
