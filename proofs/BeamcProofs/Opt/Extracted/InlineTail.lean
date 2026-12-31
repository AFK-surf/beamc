import BeamcProofs.Opt.Extracted.InlineValues

namespace BeamcProofs.Opt.Extracted.InlineTail

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open InlineLayout InlineValues

def rowAt (functions : Functions) (caller : Usize) (index : Nat) : Option ssa.SsaBlock :=
  (functions.val[caller.val]?).bind fun f => f.blocks.val[index]?

private theorem rowAt_set {functions : Functions} {caller : Usize} {f : ssa.SsaFunction} {i : Nat}
    (inside : caller.val < functions.val.length) :
    rowAt (functions.set caller f) caller i = f.blocks.val[i]? := by
  simp only [rowAt, alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside, Option.bind_some]

private theorem findFunction {functions : Functions} {caller : Usize} {f : ssa.SsaFunction}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction)
      functions caller = ok f) :
    functions.val[caller.val]? = some f := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  exact List.getElem?_eq_getElem inside

private theorem old_row {functions : Functions} {caller : Usize} {f : ssa.SsaFunction}
    {i : Nat} {inside : caller.val < functions.val.length} (placed : f = functions.val[caller.val])
    {g : ssa.SsaFunction} (same : g.blocks = f.blocks) :
    rowAt (functions.set caller g) caller i = rowAt functions caller i := by
  rw [rowAt_set inside, same]
  simp only [rowAt, List.getElem?_eq_getElem inside, ← placed, Option.bind_some]

private theorem fresh_results {v v' : Functions} {fx fx' : opt.facts.Facts}
    {ci r : Usize} {callee : U32} {rts : alloc.vec.Vec ssa.ValType} {ds ds' : Values}
    (allocated : opt.inline.inline_site_loop5_loop0 v fx ci callee rts ds r = ok (v', fx', ds'))
    (i : Nat) : rowAt v' ci i = rowAt v ci i := by
  unfold opt.inline.inline_site_loop5_loop0 at allocated
  refine loop_partial _ (fun (f, _, _, _) => rowAt f ci i = rowAt v ci i)
    (fun (f, _, _) => rowAt f ci i = rowAt v ci i) ?_ _ rfl _ allocated
  rintro ⟨fs, facts, dests, index⟩ prior
  constructor
  · intro result exit
    simp only [opt.inline.inline_site_loop5_loop0.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨⟨_, _, _⟩, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨updated, facts', dests', index'⟩ advance
    simp only [opt.inline.inline_site_loop5_loop0.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, _, _⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨_, row, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      exact (old_row row (allocate_shape allocated).2.1).trans prior
    · cases Result.ok_injective advance

private theorem patch_other_row {functions : Functions} {caller block : Usize} {term : ssa.SsaTerm}
    {instruction : ssa.SsaInstr} {facts : opt.facts.Facts} {start : Usize}
    {next : Functions × opt.facts.Facts × Usize} {k : Nat}
    (different : block.val ≠ k)
    (run : (do
      let (f, writeFn) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) functions caller
      let (old, writeOld) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) f.blocks block
      let instructions ← alloc.vec.Vec.push old.instrs instruction
      let rows := writeOld { old with instrs := instructions }
      let (row, writeRow) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) rows block
      let index ← start + 1#usize
      ok (cont (writeFn {f with blocks := writeRow {row with term := term}}, facts, index) :
        ControlFlow (Functions × opt.facts.Facts × Usize) (Functions × opt.facts.Facts))) =
        ok (cont next)) :
    rowAt next.1 caller k = rowAt functions caller k := by
  obtain ⟨⟨f, _⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, old, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, changed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, same, rfl⟩ := vidx_mut_ok _ _ _ _ opened
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ old
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ changed
  cases Result.ok_injective run
  rw [rowAt_set inside]
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different, rowAt,
    List.getElem?_eq_getElem inside, ← same, Option.bind_some]

private def IsJump (row : ssa.SsaBlock) : Prop :=
  ∃ target args, row.term = .Jump target args

/-- Tail-call repair only writes copied rows, and already ordinary return
jumps stay in the rows where the production splice installed them. -/
theorem tail_preserves {initial final : Functions} {facts updated : opt.facts.Facts}
    {callee : Blocks} {caller index : Usize} {continuation base : U32}
    {k : Nat} {row : ssa.SsaBlock}
    (stable : k < base.val ∨ IsJump row)
    (initialRow : rowAt initial caller k = some row)
    (run : opt.inline.inline_site_loop5 initial facts caller callee continuation base index =
      ok (final, updated)) :
    rowAt final caller k = some row := by
  unfold opt.inline.inline_site_loop5 at run
  refine loop_partial _ (fun (now, _, _) => rowAt now caller k = some row)
    (fun (now, _) => rowAt now caller k = some row) ?_ _ initialRow _ run
  rintro ⟨fs, fx, q⟩ prior
  constructor
  · intro result exit
    simp only [opt.inline.inline_site_loop5.body] at exit
    split at exit
    · obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨_, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      obtain ⟨term, _, exit⟩ := (bind_eq_ok _ _ _).mp exit
      cases term <;> simp [bind_eq_ok] at exit
    · cases Result.ok_injective exit
      exact prior
  · rintro ⟨next, nextFacts, q'⟩ advance
    simp only [opt.inline.inline_site_loop5.body] at advance
    split at advance
    · obtain ⟨amount, cast, advance⟩ := (bind_eq_ok _ _ _).mp advance
      have sameBase : amount.val = base.val := by
        have eq := Result.ok_injective (by simpa only [lift] using cast)
        rw [← eq]
        exact BeamcProofs.Ssa.cast_usize _
      obtain ⟨bi, add, advance⟩ := (bind_eq_ok _ _ _).mp advance
      have address : bi.val = base.val + q.val := by
        have sum := UScalar.add_equiv amount q
        rw [add] at sum
        exact sum.2.1.trans (congrArg (· + q.val) sameBase)
      obtain ⟨f, fn, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨selected, found, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨term, copied, advance⟩ := (bind_eq_ok _ _ _).mp advance
      have actual := Result.ok_injective ((MergeBlocks.clone_term selected.term).symm.trans copied)
      have selectedRow : rowAt fs caller bi.val = some selected := by
        obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ found
        simp only [rowAt, findFunction fn, Option.bind_some, List.getElem?_eq_getElem inside, eq]
      have different {t : ssa.SsaTerm} (termEq : selected.term = t)
          (tail : ∀ target args, t ≠ .Jump target args) : bi.val ≠ k := by
        intro same
        rcases stable with before | jump
        · omega
        · rw [same, prior] at selectedRow
          have chosen := Option.some.inj selectedRow
          obtain ⟨target, args, oldJump⟩ := jump
          exact tail target args (termEq.symm.trans (chosen ▸ oldJump))
      cases kind : term <;> rw [kind] at advance
      all_goals try
        (obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
         cases Result.ok_injective advance
         exact prior)
      all_goals
        have notAt : bi.val ≠ k := different (actual.trans kind) (by intro _ _ eq; cases eq)
      case TailCallDirect callee args =>
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨_, _, _⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        exact (patch_other_row notAt advance).trans ((fresh_results allocated k).trans prior)
      all_goals
        obtain ⟨⟨_, _⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨_, _, _⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, same, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        exact (patch_other_row notAt advance).trans ((old_row same (allocate_shape allocated).2.1).trans prior)
    · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.InlineTail
