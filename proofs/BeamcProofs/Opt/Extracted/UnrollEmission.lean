import BeamcProofs.Opt.Extracted.ForwardRewrite

namespace BeamcProofs.Opt.Extracted.UnrollEmission

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)

abbrev Code := alloc.vec.Vec ssa.SsaInstr
abbrev Values := alloc.vec.Vec ssa.ValId

theorem push_blocks {f g : ssa.SsaFunction} {ty : ssa.ValType} {v : ssa.ValId}
    (run : opt.spec.push_val f ty = ok (v, g)) : g.blocks = f.blocks := by
  unfold opt.spec.push_val at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  rfl

private theorem fresh_blocks {f g : ssa.SsaFunction} {src dst : ssa.ValId}
    (run : opt.spec.fresh_like f src = ok (dst, g)) : g.blocks = f.blocks := by
  unfold opt.spec.fresh_like at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact push_blocks run

private theorem clone_defs_blocks {f g : ssa.SsaFunction} {map map' : Slice ssa.ValId}
    {defs : Values} {k : Usize}
    (run : opt.spec.clone_with_fresh_defs_loop f map defs k = ok (g, map')) :
    g.blocks = f.blocks := by
  unfold opt.spec.clone_with_fresh_defs_loop at run
  refine loop_partial _ (fun (cur, _, _) => cur.blocks = f.blocks)
    (fun (cur, _) => cur.blocks = f.blocks) ?_ _ rfl _ run
  rintro ⟨cur, m, i⟩ prior
  constructor
  · intro out exit
    simp only [opt.spec.clone_with_fresh_defs_loop.body] at exit
    split at exit
    · simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, m', i'⟩ advance
    simp only [opt.spec.clone_with_fresh_defs_loop.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, allocated⟩, fresh, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact (fresh_blocks fresh).trans prior
    · cases Result.ok_injective advance

theorem clone_blocks {f g : ssa.SsaFunction} {src dst : ssa.SsaInstr}
    {map map' : Slice ssa.ValId}
    (run : opt.spec.clone_with_fresh_defs f src map = ok (dst, g, map')) :
    g.blocks = f.blocks := by
  unfold opt.spec.clone_with_fresh_defs at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact clone_defs_blocks allocated

theorem param_blocks {f g : ssa.SsaFunction} {old newParams installed : Values} {k : Usize}
    (run : opt.spec.unroll_one_loop0 f old newParams k = ok (g, installed)) :
    g.blocks = f.blocks := by
  unfold opt.spec.unroll_one_loop0 at run
  refine loop_partial _ (fun (cur, _, _) => cur.blocks = f.blocks)
    (fun (cur, _) => cur.blocks = f.blocks) ?_ _ rfl _ run
  rintro ⟨cur, params, i⟩ prior
  constructor
  · intro out exit
    simp only [opt.spec.unroll_one_loop0.body] at exit
    split at exit
    · simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, params', i'⟩ advance
    simp only [opt.spec.unroll_one_loop0.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _⟩, fresh, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact (fresh_blocks fresh).trans prior
    · cases Result.ok_injective advance

theorem offset_blocks {f g : ssa.SsaFunction} {amount k : I64}
    {initial final : Code} {ids ids' : Values}
    (run : opt.spec.unroll_one_loop3 f amount initial ids k = ok (g, final, ids')) :
    g.blocks = f.blocks := by
  unfold opt.spec.unroll_one_loop3 at run
  refine loop_partial _ (fun (cur, _, _, _) => cur.blocks = f.blocks)
    (fun (cur, _, _) => cur.blocks = f.blocks) ?_ _ rfl _ run
  rintro ⟨cur, code, offsets, i⟩ prior
  constructor
  · intro out exit
    simp only [opt.spec.unroll_one_loop3.body] at exit
    split at exit
    · simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, code', offsets', i'⟩ advance
    simp only [opt.spec.unroll_one_loop3.body] at advance
    split at advance
    · obtain ⟨⟨_, _⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact (push_blocks allocated).trans prior
    · cases Result.ok_injective advance

set_option maxHeartbeats 600000 in
theorem header_blocks {f g : ssa.SsaFunction} {k stop k' : Usize} {map map' : Values}
    {source initial final : Code} {ty ty' : ssa.ValType}
    (run : opt.spec.unroll_one_loop2 f k map source stop initial ty =
      ok (g, k', map', final, ty')) : g.blocks = f.blocks := by
  unfold opt.spec.unroll_one_loop2 at run
  refine loop_partial _ (fun (cur, _, _, _, _) => cur.blocks = f.blocks)
    (fun (cur, _, _, _, _) => cur.blocks = f.blocks) ?_ _ rfl _ run
  rintro ⟨cur, i, m, code, t⟩ prior
  constructor
  · intro out exit
    simp only [opt.spec.unroll_one_loop2.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, i', m', code', t'⟩ advance
    simp only [opt.spec.unroll_one_loop2.body] at advance
    split at advance
    · obtain ⟨instr, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _, _⟩, taken, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have same : next.blocks = cur.blocks := by
        cases instr <;> try
          exact congrArg ssa.SsaFunction.blocks (Prod.mk.inj (Result.ok_injective taken)).1.symm
        case ConstSmall =>
          obtain ⟨⟨_, _⟩, _, branch⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨⟨_, _, _⟩, cloned, branch⟩ := (bind_eq_ok _ _ _).mp branch
          obtain ⟨_, _, branch⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective branch
          exact clone_blocks cloned
        case CmpEq =>
          obtain ⟨_, _, branch⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨_, _, branch⟩ := (bind_eq_ok _ _ _).mp branch
          exact congrArg ssa.SsaFunction.blocks (Prod.mk.inj (Result.ok_injective branch)).1.symm
        case Prim dst op args fail =>
          obtain ⟨⟨_, _, _⟩, selected, branch⟩ := (bind_eq_ok _ _ _).mp taken
          cases Result.ok_injective branch
          split at selected <;> try
            exact congrArg ssa.SsaFunction.blocks (Prod.mk.inj (Result.ok_injective selected)).1.symm
          obtain ⟨_, _, selected⟩ := (bind_eq_ok _ _ _).mp selected
          split at selected
          · obtain ⟨⟨_, _⟩, _, selected⟩ := (bind_eq_ok _ _ _).mp selected
            obtain ⟨⟨_, _, _⟩, cloned, selected⟩ := (bind_eq_ok _ _ _).mp selected
            obtain ⟨_, _, selected⟩ := (bind_eq_ok _ _ _).mp selected
            cases Result.ok_injective selected
            exact clone_blocks cloned
          · exact congrArg ssa.SsaFunction.blocks (Prod.mk.inj (Result.ok_injective selected)).1.symm
      exact same.trans prior
    · cases Result.ok_injective advance

theorem deopt_blocks {f g : ssa.SsaFunction} {map map' : Values}
    {source initial final : Code} {k : Usize}
    (run : opt.spec.unroll_one_loop10 f map source initial k = ok (g, map', final)) :
    g.blocks = f.blocks := by
  unfold opt.spec.unroll_one_loop10 at run
  refine loop_partial _ (fun (cur, _, _, _) => cur.blocks = f.blocks)
    (fun (cur, _, _) => cur.blocks = f.blocks) ?_ _ rfl _ run
  rintro ⟨cur, m, code, i⟩ prior
  constructor
  · intro out exit
    simp only [opt.spec.unroll_one_loop10.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, m', code', i'⟩ advance
    simp only [opt.spec.unroll_one_loop10.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _⟩, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _⟩, cloned, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact (clone_blocks cloned).trans prior
    · cases Result.ok_injective advance

/-- Before the new blocks are appended, emission can allocate values and
append instructions. The old block table and the already emitted code stay intact. -/
structure Extends (f g : ssa.SsaFunction) (code code' : Code) : Prop where
  blocks : g.blocks = f.blocks
  prefixCode : ∃ rest, code'.val = code.val ++ rest

theorem Extends.refl (f : ssa.SsaFunction) (code : Code) : Extends f f code code :=
  ⟨rfl, ⟨[], by simp⟩⟩

theorem Extends.trans {f g h : ssa.SsaFunction} {code code' code'' : Code}
    (a : Extends f g code code') (b : Extends g h code' code'') : Extends f h code code'' := by
  obtain ⟨aTail, aEq⟩ := a.prefixCode
  obtain ⟨bTail, bEq⟩ := b.prefixCode
  exact ⟨b.blocks.trans a.blocks, aTail ++ bTail, by simp only [bEq, aEq, List.append_assoc]⟩

private theorem Extends.pushed {f g : ssa.SsaFunction} {code code' : Code} {instr : ssa.SsaInstr}
    (same : g.blocks = f.blocks) (push : alloc.vec.Vec.push code instr = ok code') :
    Extends f g code code' :=
  ⟨same, [instr], push_ok _ _ _ push⟩

private theorem tree_level {f g : ssa.SsaFunction} {code code' : Code}
    {ovf : Option ssa.BlockId} {level v v' : Values} {i j : Usize}
    (run : opt.spec.tree_sum_loop0_loop0 f code ovf level v i = ok (g, code', v', j)) :
    Extends f g code code' := by
  unfold opt.spec.tree_sum_loop0_loop0 at run
  refine loop_partial _ (fun (a, b, _, _) => Extends f a code b)
    (fun (a, b, _, _) => Extends f a code b) ?_ _ (.refl _ _) _ run
  rintro ⟨current, emitted, nextLevel, k⟩ prior
  constructor
  · intro result exit
    simp only [opt.spec.tree_sum_loop0_loop0.body] at exit
    obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
    split at exit
    · simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨updated, emitted', level', k'⟩ advance
    simp only [opt.spec.tree_sum_loop0_loop0.body] at advance
    obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
    split at advance
    · obtain ⟨⟨_, _⟩, alloc, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact prior.trans (.pushed (push_blocks alloc) pushed)
    · cases Result.ok_injective advance

private theorem tree_levels {f g : ssa.SsaFunction} {code code' : Code}
    {ovf : Option ssa.BlockId} {xs xs' : Values}
    (run : opt.spec.tree_sum_loop0 f code ovf xs = ok (g, code', xs')) :
    Extends f g code code' := by
  unfold opt.spec.tree_sum_loop0 at run
  refine loop_partial _ (fun (a, b, _) => Extends f a code b)
    (fun (a, b, _) => Extends f a code b) ?_ _ (.refl _ _) _ run
  rintro ⟨current, emitted, level⟩ prior
  constructor
  · intro result exit
    simp only [opt.spec.tree_sum_loop0.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨allocated, codeNew, nextLevel, k⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      change (if k < level.len then do
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) level k
          let newLevel ← alloc.vec.Vec.push nextLevel v
          ok (cont (allocated, codeNew, newLevel))
        else ok (cont (allocated, codeNew, nextLevel))) = _ at exit
      split at exit
      · simp [bind_eq_ok] at exit
      · cases Result.ok_injective exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨updated, emitted', level'⟩ advance
    simp only [opt.spec.tree_sum_loop0.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨allocated, codeNew, nextLevel, k⟩, levelRun, advance⟩ := (bind_eq_ok _ _ _).mp advance
      change (if k < level.len then do
          let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) level k
          let newLevel ← alloc.vec.Vec.push nextLevel v
          ok (cont (allocated, codeNew, newLevel))
        else ok (cont (allocated, codeNew, nextLevel))) = _ at advance
      split at advance
      · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        exact prior.trans (tree_level levelRun)
      · cases Result.ok_injective advance
        exact prior.trans (tree_level levelRun)
    · cases Result.ok_injective advance

private theorem tree_extends {f g : ssa.SsaFunction} {code code' : Code}
    {ovf : Option ssa.BlockId} {xs : Slice ssa.ValId} {sum : ssa.ValId}
    (run : opt.spec.tree_sum f code xs ovf = ok (sum, g, code')) :
    Extends f g code code' := by
  unfold opt.spec.tree_sum at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, tree, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact tree_levels tree

theorem reduction_extends {f g : ssa.SsaFunction} {code code' : Code}
    {hp p4 cur cur' : Values} {red : alloc.vec.Vec Usize} {k : Usize}
    {addends : alloc.vec.Vec Values} {ovf : alloc.vec.Vec (Option ssa.BlockId)}
    (run : opt.spec.unroll_one_loop6 f hp red p4 k cur addends ovf code = ok (g, cur', code')) :
    Extends f g code code' := by
  unfold opt.spec.unroll_one_loop6 at run
  refine loop_partial _ (fun (a, _, _, b) => Extends f a code b)
    (fun (a, _, b) => Extends f a code b) ?_ _ (.refl _ _) _ run
  rintro ⟨current, i, args, emitted⟩ prior
  constructor
  · intro result exit
    simp only [opt.spec.unroll_one_loop6.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, i', args', emitted'⟩ advance
    simp only [opt.spec.unroll_one_loop6.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _⟩, taken, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      split at taken
      · obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
        obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
        split at taken
        · cases Result.ok_injective taken
          exact prior
        · obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨⟨_, _, _⟩, tree, taken⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨⟨_, _⟩, allocated, taken⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨_, pushed, taken⟩ := (bind_eq_ok _ _ _).mp taken
          obtain ⟨⟨_, _⟩, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
          cases Result.ok_injective taken
          exact prior.trans ((tree_extends tree).trans (.pushed (push_blocks allocated) pushed))
      · cases Result.ok_injective taken
        exact prior
    · cases Result.ok_injective advance

set_option maxHeartbeats 1400000 in
private theorem copy_body {f g : ssa.SsaFunction} {source code code' : Code}
    {counter stepIdx d4 iu k : Usize} {red : alloc.vec.Vec Usize}
    {fail : Option ssa.BlockId} {p4 steps map map' cur : Values}
    {adds adds' : alloc.vec.Vec Values} {ovf ovf' : alloc.vec.Vec (Option ssa.BlockId)}
    {reads : Bool} {last last' : Option ssa.SsaInstr}
    (run : opt.spec.unroll_one_loop5_loop1 f counter stepIdx source red d4 fail
      p4 steps map cur adds ovf code reads last iu k = ok (g, map', adds', ovf', code', last')) :
    Extends f g code code' := by
  unfold opt.spec.unroll_one_loop5_loop1 at run
  refine loop_partial _ (fun (a, _, _, _, b, _, _) => Extends f a code b)
    (fun (a, _, _, _, b, _) => Extends f a code b) ?_ _ (.refl _ _) _ run
  rintro ⟨current, m, sums, exits, emitted, deferred, i⟩ prior
  constructor
  · intro result exit
    simp only [opt.spec.unroll_one_loop5_loop1.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _, _, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨updated, m', sums', exits', emitted', deferred', i'⟩ advance
    simp only [opt.spec.unroll_one_loop5_loop1.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _⟩, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨instr, clonedFn, _⟩, cloned, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _, _, _, _⟩, taken, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have clonedBlocks := clone_blocks cloned
      refine prior.trans ?_
      split at taken
      · obtain ⟨⟨_, _⟩, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
        obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
        obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
        obtain ⟨⟨_, _⟩, pushed, taken⟩ := (bind_eq_ok _ _ _).mp taken
        cases Result.ok_injective taken
        split at pushed <;> try split at pushed
        all_goals
          simp only [bind_eq_ok, Result.ok.injEq, Prod.mk.injEq] at pushed
          first
          | (obtain ⟨_, pushed, rfl, _⟩ := pushed
             exact .pushed clonedBlocks pushed)
          | (obtain ⟨rfl, _⟩ := pushed
             exact ⟨clonedBlocks, [], by simp⟩)
      · obtain ⟨_, _, taken⟩ := (bind_eq_ok _ _ _).mp taken
        obtain ⟨⟨_, _, _, _, _⟩, branch, taken⟩ := (bind_eq_ok _ _ _).mp taken
        cases Result.ok_injective taken
        split at branch
        · obtain ⟨⟨_, _, _, _⟩, sum, branch⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective branch
          refine ⟨?_, [], by simp⟩
          cases instr <;> simp only [Result.ok.injEq, Prod.mk.injEq] at sum
          all_goals try exact (congrArg ssa.SsaFunction.blocks sum.1.symm).trans clonedBlocks
          obtain ⟨_, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨_, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨_, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨⟨_, _⟩, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨⟨_, _⟩, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨_, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨⟨_, _⟩, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          obtain ⟨⟨_, _⟩, _, sum⟩ := (bind_eq_ok _ _ _).mp sum
          have same := (Prod.mk.inj (Result.ok_injective sum)).1
          exact (congrArg ssa.SsaFunction.blocks same.symm).trans clonedBlocks
        · obtain ⟨⟨_, _⟩, _, branch⟩ := (bind_eq_ok _ _ _).mp branch
          obtain ⟨_, pushed, branch⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective branch
          exact .pushed clonedBlocks pushed
    · cases Result.ok_injective advance

theorem copies_extend {f g : ssa.SsaFunction} {source code code' : Code}
    {counter stepIdx d4 iu k : Usize} {red : alloc.vec.Vec Usize}
    {fail : Option ssa.BlockId} {hp p4 steps map cur cur' jump : Values}
    {adds adds' : alloc.vec.Vec Values} {ovf ovf' : alloc.vec.Vec (Option ssa.BlockId)}
    {reads : Bool} {last last' : Option ssa.SsaInstr}
    (run : opt.spec.unroll_one_loop5 f counter stepIdx hp source jump red d4 fail
      p4 k steps map cur adds ovf code reads last iu = ok (g, cur', adds', ovf', code', last')) :
    Extends f g code code' := by
  unfold opt.spec.unroll_one_loop5 at run
  refine loop_partial _ (fun (a, _, _, _, _, _, b, _, _) => Extends f a code b)
    (fun (a, _, _, _, b, _) => Extends f a code b) ?_ _ (.refl _ _) _ run
  rintro ⟨curFn, q, m, args, sums, exits, emitted, deferred, i⟩ prior
  constructor
  · intro result exit
    simp only [opt.spec.unroll_one_loop5.body] at exit
    obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _, _, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨updated, q', m', args', sums', exits', emitted', deferred', i'⟩ advance
    simp only [opt.spec.unroll_one_loop5.body] at advance
    obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _, _, _, _⟩, copied, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _⟩, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact prior.trans (copy_body copied)
    · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.UnrollEmission
