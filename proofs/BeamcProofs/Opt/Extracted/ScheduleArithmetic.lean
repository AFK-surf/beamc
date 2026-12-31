import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Opt.Extracted.ScheduleArithmetic

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

abbrev Blocks := alloc.vec.Vec ssa.SsaBlock
abbrev Operands := alloc.vec.Vec ssa.ValId

/-- One accepted scheduler edit. The code and side exits are exactly the
ones read by the extracted adjacent-pair test. -/
structure Swap (before after : ssa.SsaFunction) where
  row : Usize
  first : Usize
  second : Usize
  adjacent : second - 1#usize = ok first
  block : ssa.SsaBlock
  blockAt : before.blocks.val[row.val]? = some block
  left : ssa.SsaInstr
  right : ssa.SsaInstr
  leftAt : block.instrs.val[first.val]? = some left
  rightAt : block.instrs.val[second.val]? = some right
  leftDst : ssa.ValId
  rightDst : ssa.ValId
  leftArgs : Operands
  rightArgs : Operands
  leftExit : Option ssa.BlockId
  rightExit : Option ssa.BlockId
  leftArith : opt.rewrite.is_pure_arith_side_eq before left = ok (some (leftDst, leftArgs, leftExit))
  rightArith : opt.rewrite.is_pure_arith_side_eq before right = ok (some (rightDst, rightArgs, rightExit))
  sameExit : opt.rewrite.same_arithmetic_exit leftExit rightExit = ok true
  independentLeft : opt.rewrite.uses_val rightArgs.deref leftDst = ok false
  independentRight : opt.rewrite.uses_val leftArgs.deref rightDst = ok false
  distinct : core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId
    leftDst rightDst = ok true
  result : Slice ssa.SsaInstr
  swapped : core.slice.Slice.swap block.instrs.slice first second = ok result
  writeback : after = { before with blocks := before.blocks.set row { block with instrs := ⟨result⟩ } }

abbrev History := Relation.ReflTransGen (fun f g => Nonempty (Swap f g))

private theorem lookup {α : Type} {xs : alloc.vec.Vec α} {i : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs i = ok x) :
    xs.val[i.val]? = some x := by
  obtain ⟨inside, value⟩ := vidx_ok _ _ _ read
  exact (List.getElem?_eq_getElem inside).trans (congrArg some value.symm)

set_option maxHeartbeats 1000000 in
private theorem inner_step {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {row cursor count : Usize} {before after : Blocks} {swaps next : U32}
    (run : opt.rewrite.schedule_coalesce_adjacent_arith_loop0_loop0.body f.id f.mod_atom f.fun_atom
      f.arity f.conv f.param_types f.ret_types f.val_types defs row before swaps cursor =
        ok (.cont (after, next, count))) :
    History { f with blocks := before } { f with blocks := after } := by
  unfold opt.rewrite.schedule_coalesce_adjacent_arith_loop0_loop0.body at run
  split at run
  · obtain ⟨left, adjacent, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨block, blockRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨first, firstRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a, leftArith, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨second, secondRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨b, rightArith, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨updated, total⟩, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    have blocksEq := congrArg (fun state : Blocks × U32 × Usize => state.1)
      (ControlFlow.cont.inj (ok_injective run))
    change updated = after at blocksEq
    subst after
    cases a with
    | none => cases ok_injective edit; exact .refl
    | some firstOp =>
      cases b with
      | none => cases ok_injective edit; exact .refl
      | some secondOp =>
        obtain ⟨leftDst, leftArgs, leftExit⟩ := firstOp
        obtain ⟨rightDst, rightArgs, rightExit⟩ := secondOp
        dsimp only at edit
        obtain ⟨exit, exits, edit⟩ := (bind_eq_ok _ _ _).mp edit
        split at edit <;> try (cases ok_injective edit; exact .refl)
        rename_i same
        obtain ⟨readsLeft, leftReads, edit⟩ := (bind_eq_ok _ _ _).mp edit
        split at edit <;> try (cases ok_injective edit; exact .refl)
        rename_i noLeft
        obtain ⟨readsRight, rightReads, edit⟩ := (bind_eq_ok _ _ _).mp edit
        split at edit <;> try (cases ok_injective edit; exact .refl)
        rename_i noRight
        obtain ⟨different, distinct, edit⟩ := (bind_eq_ok _ _ _).mp edit
        split at edit <;> try (cases ok_injective edit; exact .refl)
        rename_i differentDsts
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        split at edit <;> try (cases ok_injective edit; exact .refl)
        split at edit <;> try (cases ok_injective edit; exact .refl)
        split at edit <;> try (cases ok_injective edit; exact .refl)
        obtain ⟨⟨read, put⟩, opened, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨inside, value, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        have readAt : before.val[row.val]? = some read := by
          rw [List.getElem?_eq_getElem inside, value]
        have sameBlock := Option.some.inj ((lookup blockRead).symm.trans readAt)
        rw [← sameBlock] at edit
        simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at edit
        obtain ⟨result, swapped, edit⟩ := (bind_eq_ok _ _ _).mp edit
        obtain ⟨_, _, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases ok_injective edit
        exact .single ⟨⟨row, left, cursor, adjacent, block, lookup blockRead, first, second,
          lookup firstRead, lookup secondRead, leftDst, rightDst, leftArgs, rightArgs, leftExit, rightExit,
          leftArith, rightArith, same ▸ exits, (Bool.eq_false_of_not_eq_true noLeft) ▸ leftReads,
          (Bool.eq_false_of_not_eq_true noRight) ▸ rightReads, differentDsts ▸ distinct,
          result, swapped, rfl⟩⟩
  · cases ok_injective run

private theorem inner_history {f : ssa.SsaFunction} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {row cursor : Usize} {swaps total : U32} {after : Blocks}
    (ran : opt.rewrite.schedule_coalesce_adjacent_arith_loop0_loop0 f.id f.mod_atom f.fun_atom
      f.arity f.conv f.param_types f.ret_types f.blocks f.val_types defs swaps row cursor = ok (after, total)) :
    History f { f with blocks := after } := by
  unfold opt.rewrite.schedule_coalesce_adjacent_arith_loop0_loop0 at ran
  refine loop_partial _ (fun (blocks, _, _) => History f { f with blocks := blocks })
    (fun (blocks, _) => History f { f with blocks := blocks }) ?_ _ .refl _ ran
  rintro ⟨blocks, count, cur⟩ prior
  constructor
  · intro out done
    change opt.rewrite.schedule_coalesce_adjacent_arith_loop0_loop0.body f.id f.mod_atom f.fun_atom
      f.arity f.conv f.param_types f.ret_types f.val_types defs row blocks count cur = ok (.done out) at done
    unfold opt.rewrite.schedule_coalesce_adjacent_arith_loop0_loop0.body at done
    split at done
    · obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨⟨_, _⟩, _, done⟩ := (bind_eq_ok _ _ _).mp done
      cases ok_injective done
    · cases ok_injective done
      exact prior
  · rintro ⟨next, newCount, newCursor⟩ advance
    exact prior.trans (inner_step (f := f) advance)

/-- The full extracted scheduler performs exactly a chain of its accepted
adjacent swaps, including across rows. -/
theorem schedule_history {f g : ssa.SsaFunction} {count : U32}
    (ran : opt.rewrite.schedule_coalesce_adjacent_arith f = ok (count, g)) : History f g := by
  unfold opt.rewrite.schedule_coalesce_adjacent_arith at ran
  obtain ⟨defs, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨id, m, n, a, cc, ps, rs, blocks, types, total⟩, scanned, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases ok_injective ran
  unfold opt.rewrite.schedule_coalesce_adjacent_arith_loop0 at scanned
  refine loop_partial _ (fun (current, _, _) => History f current)
    (fun (id, m, n, a, cc, ps, rs, code, types, _) =>
      History f ⟨id, m, n, a, cc, ps, rs, code, types⟩) ?_ _ .refl _ scanned
  rintro ⟨current, swaps, row⟩ prior
  constructor
  · intro out done
    change opt.rewrite.schedule_coalesce_adjacent_arith_loop0.body defs current swaps row = ok (.done out) at done
    unfold opt.rewrite.schedule_coalesce_adjacent_arith_loop0.body at done
    dsimp only at done
    split at done
    · obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      split at done
      · obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
        obtain ⟨⟨_, _⟩, _, done⟩ := (bind_eq_ok _ _ _).mp done
        obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
        cases ok_injective done
      · obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
        cases ok_injective done
    · cases ok_injective done
      exact prior
  · rintro ⟨updated, next, cursor⟩ advance
    change opt.rewrite.schedule_coalesce_adjacent_arith_loop0.body defs current swaps row =
      ok (.cont (updated, next, cursor)) at advance
    unfold opt.rewrite.schedule_coalesce_adjacent_arith_loop0.body at advance
    dsimp only at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      split at advance
      · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨_, _⟩, pass, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases ok_injective advance
        exact prior.trans (inner_history pass)
      · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases ok_injective advance
        exact prior
    · cases ok_injective advance

end BeamcProofs.Opt.Extracted.ScheduleArithmetic
