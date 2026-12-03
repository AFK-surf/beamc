import BeamcProofs.Opt.Extracted.EscapeSanitizeStep
import BeamcProofs.Opt.EscapeNoEscape
import BeamcProofs.Opt.EscapeReuse
import BeamcProofs.Opt.EscapeUnique
import BeamcProofs.Opt.Extracted.BsmContextSeeds

namespace BeamcProofs.Opt.Extracted.EscapeFlags

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize)
open Specret (Functions open_row read_row)

def setSend : ssa.SsaInstr → ssa.SsaInstr
  | .Send dst pid msg _ => .Send dst pid msg true
  | instr => instr

structure FlagWrite (before : Functions) (fi b i : Usize)
    (old new : ssa.SsaInstr) (after : Functions) where
  fn : ssa.SsaFunction
  block : ssa.SsaBlock
  atFn : before.val[fi.val]? = some fn
  atBlock : fn.blocks.val[b.val]? = some block
  atInstr : block.instrs.val[i.val]? = some old
  written : after = before.set fi
    { fn with blocks := fn.blocks.set b { block with instrs := block.instrs.set i new } }

private theorem opened_write {before : Functions} {fi b i : Usize} {f : ssa.SsaFunction} {row : ssa.SsaBlock}
    {old new : ssa.SsaInstr}
    {putFn : ssa.SsaFunction → Functions} {putBlock : ssa.SsaBlock → Specret.Blocks}
    {putInstr : ssa.SsaInstr → alloc.vec.Vec ssa.SsaInstr}
    (fnAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) before fi = ok (f, putFn))
    (blockAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks b = ok (row, putBlock))
    (instrAt : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) row.instrs i = ok (old, putInstr)) :
    Nonempty (FlagWrite before fi b i old new (putFn { f with blocks := putBlock { row with instrs := putInstr new } })) := by
  obtain ⟨atFn, rfl⟩ := open_row fnAt
  obtain ⟨atBlock, rfl⟩ := open_row blockAt
  obtain ⟨atInstr, rfl⟩ := open_row instrAt
  exact ⟨⟨f, row, atFn, atBlock, atInstr, rfl⟩⟩

theorem FlagWrite.rows {before after : Functions} {fi b i : Usize} {old new : ssa.SsaInstr}
    (write : FlagWrite before fi b i old new after) (same : SameOperands old new) :
    List.Forall₂ (FunctionRows SameOperands) before.val after.val := by
  have out := congrArg alloc.vec.Vec.val write.written
  rw [out, alloc.vec.Vec.set_val_eq]
  let row := { write.block with instrs := write.block.instrs.set i new }
  let updated := { write.fn with blocks := write.fn.blocks.set b row }
  refine edit_list (r := FunctionRows SameOperands) (new := updated)
    (FunctionRows.refl (r := SameOperands) fun _ => rfl) write.atFn ⟨rfl, ?_⟩
  exact replace_instruction (r := SameOperands) (fun _ => rfl) write.atBlock write.atInstr same

inductive ApplyAction (fx : opt.facts.Facts) (index : ClaimIndex) (live : Slice Bool)
    (witness : witness.EscapeWitness) (before : Functions) (stats : opt.escape.EscapeStats) :
    Functions → opt.escape.EscapeStats → Bool → Prop where
  | rejected : ApplyAction fx index live witness before stats before stats false
  | stack {after : Functions} {fn : ssa.SsaFunction} {block instr : U32}
      {defs : Definitions} {dst : ssa.ValId} {elems : Specret.Values} {old : Bool} {total : U32}
      (kind : witness.kind = .StackAlloc)
      (atFn : before.val[witness.func.val]? = some fn)
      (defined : opt.cfg.def_sites fn = ok defs)
      (definition : defs.val[witness.val.val]? = some (.Instr block instr))
      (safe : opt.escape.read_only_uses_idx fn witness.val index live = ok true)
      (write : FlagWrite before (UScalar.cast .Usize witness.func) (UScalar.cast .Usize block)
        (UScalar.cast .Usize instr) (.MakeTuple dst elems old) (.MakeTuple dst elems true) after)
      (counted : stats.stack_alloc + 1#u32 = ok total) :
      ApplyAction fx index live witness before stats after { stats with stack_alloc := total } true
  | send {after : Functions} {fn : ssa.SsaFunction} {block instr : Usize}
      {defs : Definitions} {old : ssa.SsaInstr} {total : U32}
      (kind : witness.kind = .MoveOnSend)
      (atFn : before.val[witness.func.val]? = some fn)
      (defined : opt.cfg.def_sites fn = ok defs)
      (chosen : opt.escape.last_send fn witness.val = ok (some (block, instr)))
      (safe : opt.escape.unique_tree fn defs.deref fx (UScalar.cast .Usize witness.func) witness.val = ok true)
      (write : FlagWrite before (UScalar.cast .Usize witness.func) block instr old (setSend old) after)
      (counted : stats.move_on_send + 1#u32 = ok total) :
      ApplyAction fx index live witness before stats after { stats with move_on_send := total } true
  | reuse {fn : ssa.SsaFunction} {defs : Definitions} {dead : ssa.ValId} {total : U32}
      (kind : witness.kind = .InPlaceReuse dead)
      (atFn : before.val[witness.func.val]? = some fn)
      (defined : opt.cfg.def_sites fn = ok defs)
      (safe : opt.escape.reuse_ok fn defs.deref witness.val dead = ok true)
      (counted : stats.inplace_reuse_verified + 1#u32 = ok total) :
      ApplyAction fx index live witness before stats before { stats with inplace_reuse_verified := total } true

private theorem setSend_same (i : ssa.SsaInstr) : SameOperands i (setSend i) := by
  cases i <;> rfl

theorem ApplyAction.rows {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool}
    {w : witness.EscapeWitness} {before after : Functions} {stats next : opt.escape.EscapeStats} {worked : Bool}
    (action : ApplyAction fx index live w before stats after next worked) :
    List.Forall₂ (FunctionRows SameOperands) before.val after.val := by
  cases action with
  | stack _ _ _ _ _ wrote _ => exact wrote.rows rfl
  | send _ _ _ _ _ wrote _ => exact wrote.rows (setSend_same _)
  | _ =>
    induction before.val with
    | nil => exact .nil
    | cons f _ ih => exact .cons (FunctionRows.refl (r := SameOperands) (fun _ => rfl) f) ih

set_option maxHeartbeats 900000 in
theorem apply_attempt {fx : opt.facts.Facts} {index : ClaimIndex} {live : Slice Bool} {hints : Slice witness.EscapeWitness}
    {before after : Functions} {stats next : opt.escape.EscapeStats} {i j : Usize}
    (run : opt.escape.apply_with_live_loop.body fx hints live index before stats i = ok (.cont (after, next, j))) :
    j.val = i.val + 1 ∧ ∃ w decided worked, hints.val[i.val]? = some w ∧
      ApplyAction fx index live w before stats after decided worked ∧
      (if worked then ok decided else do
        let total ← decided.rejected + 1#u32
        ok { decided with rejected := total }) = ok next := by
  simp only [opt.escape.apply_with_live_loop.body, lift, bind_ok] at run
  split at run
  · obtain ⟨w, witnessRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, decided, worked⟩, choose, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, charged, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, w, decided, worked, Bsm.slice_read witnessRead, ?_, charged⟩
    split at choose
    · obtain ⟨fn, atFn, choose⟩ := (bind_eq_ok _ _ _).mp choose
      have found := read_row atFn
      rw [cast_usize] at found
      split at choose
      · obtain ⟨defs, defined, choose⟩ := (bind_eq_ok _ _ _).mp choose
        cases kind : w.kind
        case StackAlloc =>
          rw [kind] at choose
          obtain ⟨site, atSite, choose⟩ := (bind_eq_ok _ _ _).mp choose
          have point := read_row atSite
          rw [cast_usize] at point
          cases site
          all_goals try solve | cases Result.ok_injective choose; exact .rejected
          rename_i block pos
          obtain ⟨row, atRow, choose⟩ := (bind_eq_ok _ _ _).mp choose
          obtain ⟨instr, atInstr, choose⟩ := (bind_eq_ok _ _ _).mp choose
          cases instr <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at choose
          all_goals try solve | cases Result.ok_injective choose; exact .rejected
          rename_i dst elems old
          obtain ⟨safe, verified, choose⟩ := (bind_eq_ok _ _ _).mp choose
          cases safe <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at choose
          · cases Result.ok_injective choose
            exact .rejected
          · obtain ⟨⟨_, _⟩, written, choose⟩ := (bind_eq_ok _ _ _).mp choose
            cases Result.ok_injective choose
            obtain ⟨⟨openedFn, putFn⟩, fnRead, written⟩ := (bind_eq_ok _ _ _).mp written
            obtain ⟨⟨openedBlock, putBlock⟩, blockRead, written⟩ := (bind_eq_ok _ _ _).mp written
            obtain ⟨⟨openedInstr, putInstr⟩, instrRead, written⟩ := (bind_eq_ok _ _ _).mp written
            have sameFn := Option.some.inj ((open_row fnRead).1.symm.trans (read_row atFn))
            subst openedFn
            have sameBlock := Option.some.inj ((open_row blockRead).1.symm.trans (read_row atRow))
            subst openedBlock
            have sameInstr := Option.some.inj ((open_row instrRead).1.symm.trans (read_row atInstr))
            subst openedInstr
            obtain ⟨target, edited, written⟩ := (bind_eq_ok _ _ _).mp written
            have newFlag : ssa.SsaInstr.MakeTuple dst elems true = target := Result.ok_injective edited
            subst target
            obtain ⟨_, increment, written⟩ := (bind_eq_ok _ _ _).mp written
            cases Result.ok_injective written
            obtain ⟨wrote⟩ := opened_write fnRead blockRead instrRead
            exact .stack kind found defined point verified wrote increment
        case InPlaceReuse dead =>
          rw [kind] at choose
          obtain ⟨safe, verified, choose⟩ := (bind_eq_ok _ _ _).mp choose
          cases safe <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at choose
          · cases Result.ok_injective choose
            exact .rejected
          · obtain ⟨_, updated, choose⟩ := (bind_eq_ok _ _ _).mp choose
            cases Result.ok_injective choose
            obtain ⟨_, increment, updated⟩ := (bind_eq_ok _ _ _).mp updated
            cases Result.ok_injective updated
            exact .reuse kind found defined verified increment
        case MoveOnSend =>
          rw [kind] at choose
          obtain ⟨position, located, choose⟩ := (bind_eq_ok _ _ _).mp choose
          cases position with
          | none =>
            cases Result.ok_injective choose
            exact .rejected
          | some position =>
            obtain ⟨b, k⟩ := position
            obtain ⟨safe, verified, choose⟩ := (bind_eq_ok _ _ _).mp choose
            cases safe <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at choose
            · cases Result.ok_injective choose
              exact .rejected
            · obtain ⟨⟨_, _⟩, written, choose⟩ := (bind_eq_ok _ _ _).mp choose
              cases Result.ok_injective choose
              obtain ⟨⟨openedFn, putFn⟩, fnRead, written⟩ := (bind_eq_ok _ _ _).mp written
              obtain ⟨⟨openedBlock, putBlock⟩, blockRead, written⟩ := (bind_eq_ok _ _ _).mp written
              obtain ⟨⟨openedInstr, putInstr⟩, instrRead, written⟩ := (bind_eq_ok _ _ _).mp written
              obtain ⟨target, edited, written⟩ := (bind_eq_ok _ _ _).mp written
              obtain ⟨_, increment, written⟩ := (bind_eq_ok _ _ _).mp written
              have shape : setSend openedInstr = target := by
                cases openedInstr <;> exact Result.ok_injective edited
              subst target
              cases Result.ok_injective written
              obtain ⟨wrote⟩ := opened_write fnRead blockRead instrRead
              exact .send kind found defined located verified wrote increment
      · cases Result.ok_injective choose
        exact .rejected
    · cases Result.ok_injective choose
      exact .rejected
  · cases Result.ok_injective run

end BeamcProofs.Opt.Extracted.EscapeFlags
