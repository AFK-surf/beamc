import BeamcProofs.Opt.Extracted.SroaCallRows
import BeamcProofs.Opt.Extracted.SroaAppend
import BeamcProofs.Opt.FullPassSound.Gvn.OperandLayout
/-
  A call edit keeps the caller's closure clauses.

  Substituting uses keeps each closure's lambda and capture count, dropping
  projections and redirecting a call drop or change no closure, so the
  edited caller has exactly the caller's closure clauses, in order
  (`CallEdit.make_fun_pairs`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions Instructions)

/-- The closure clause of one instruction. -/
def makeFunPair : ssa.SsaInstr → Option (Nat × Nat)
  | .MakeFun _ id free => some (id.val, free.val.length)
  | _ => none

theorem makeFunPairs_eq (f : ssa.SsaFunction) :
    makeFunPairs f = f.blocks.val.flatMap fun b => b.instrs.val.filterMap makeFunPair := rfl

/-- Substituting uses keeps the closure clause. -/
theorem subst_pair {x x' : ssa.SsaInstr} {table : Slice ssa.ValId}
    (rewrite : opt.ir.instr_subst_uses x table = ok x') : makeFunPair x' = makeFunPair x := by
  cases x
  case MakeFun dst id free =>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at rewrite
    change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
    rw [bind_eq_ok] at rewrite
    obtain ⟨_, changed, rewrite⟩ := rewrite
    cases Result.ok_injective rewrite
    have width := congrArg List.length
      (BeamcProofs.Opt.FullPassSound.Gvn.production_operand_list_replacement changed)
    simp only [List.length_map] at width
    simp only [makeFunPair, Option.some.injEq, Prod.mk.injEq, true_and]
    exact width
  case RecvWait v exit =>
    cases v with
    | none =>
      simp only [opt.ir.instr_subst_uses] at rewrite
      cases Result.ok_injective rewrite
      rfl
    | some t =>
      simp only [opt.ir.instr_subst_uses, bind_eq_ok] at rewrite
      obtain ⟨_, _, rewrite⟩ := rewrite
      cases Result.ok_injective rewrite
      rfl
  all_goals simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ table) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  all_goals rfl

theorem filterMap_eq_of_map {xs ys : List ssa.SsaInstr} (same : xs.map makeFunPair = ys.map makeFunPair) :
    xs.filterMap makeFunPair = ys.filterMap makeFunPair := by
  have left : xs.filterMap makeFunPair = (xs.map makeFunPair).filterMap id := by
    rw [List.filterMap_map]; rfl
  have right : ys.filterMap makeFunPair = (ys.map makeFunPair).filterMap id := by
    rw [List.filterMap_map]; rfl
  rw [left, right, same]

/-- Substituting the uses of a row keeps its closure clauses. -/
theorem rows_pairs {table : Slice ssa.ValId} {source target : alloc.vec.Vec ssa.SsaInstr}
    (rows : RewriteSubst.InstructionRows table source target) :
    target.val.filterMap makeFunPair = source.val.filterMap makeFunPair := by
  apply filterMap_eq_of_map
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases hs : source.val[i]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp hs
    rw [rows.1] at outside
    rw [List.getElem?_eq_none outside]
  | some x =>
    obtain ⟨x', at', subst⟩ := rows.2 i x hs
    rw [at']
    simp [subst_pair subst]

/-- Dropping projections drops no closure. -/
theorem filter_pairs (t : ssa.ValId) (xs : List ssa.SsaInstr) :
    (xs.filter (KeptBy t)).filterMap makeFunPair = xs.filterMap makeFunPair := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases keep : KeptBy t x = true
    · rw [List.filter_cons_of_pos keep]
      simp only [List.filterMap_cons, ih]
    · have isGet : makeFunPair x = none := by
        cases x <;> simp_all [KeptBy, makeFunPair]
      rw [List.filter_cons_of_neg keep]
      simp only [List.filterMap_cons, isGet, ih]

/-- Replacing a non-closure by a non-closure drops no closure. -/
theorem set_pairs {xs : List ssa.SsaInstr} {i : Nat} {old new : ssa.SsaInstr} (at_ : xs[i]? = some old)
    (oldNone : makeFunPair old = none) (newNone : makeFunPair new = none) :
    (xs.set i new).filterMap makeFunPair = xs.filterMap makeFunPair := by
  apply filterMap_eq_of_map
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_set]
  split
  · rename_i same
    subst same
    split
    · simp [at_, oldNone, newNone]
    · rename_i outside
      exact absurd (List.getElem?_eq_some_iff.mp at_).1 outside
  · rfl

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

theorem flatMap_of_map {α β γ : Type} {xs : List α} {ys : List β} {f : α → List γ} {g : β → List γ}
    (same : xs.map f = ys.map g) : xs.flatMap f = ys.flatMap g := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at same
  | cons x rest ih => cases ys with
    | nil => simp at same
    | cons y others =>
      simp only [List.map_cons, List.cons.injEq] at same
      simp [same.1, ih same.2]

/-- **A call edit keeps the caller's closure clauses.** -/
theorem CallEdit.make_fun_pairs (edit : CallEdit before after gi fi wid arity tuple) :
    makeFunPairs edit.updated = makeFunPairs edit.caller := by
  obtain ⟨_, _, lengths, rewritten⟩ := RewriteSubst.apply_subst_rows edit.substitute
  obtain ⟨filtered, _⟩ := projection_rows (fun _ => ()) edit.projectionPass (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
  rw [makeFunPairs_eq, makeFunPairs_eq]
  apply flatMap_of_map
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  have replacedLength : edit.replaced.val.length = edit.caller.blocks.val.length := by
    rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, List.length_set, edit.current_blocks]
  cases hc : edit.caller.blocks.val[j]? with
  | none =>
    have outside := List.getElem?_eq_none_iff.mp hc
    have outside' : edit.updated.blocks.val.length ≤ j := by
      rw [← lengths]; simp only; rw [filtered.1, replacedLength]; exact outside
    rw [List.getElem?_eq_none outside']
  | some original =>
    have inside := (List.getElem?_eq_some_iff.mp hc).1
    rw [← replacedLength] at inside
    obtain ⟨replacedRow, replacedAt⟩ : ∃ r, edit.replaced.val[j]? = some r :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨filteredRow, filteredAt, kept, _⟩ := filtered.2 j replacedRow replacedAt
    obtain ⟨_, instrs⟩ := kept inside
    obtain ⟨rewrittenRow, rewrittenAt, block⟩ := rewritten j filteredRow filteredAt
    rw [rewrittenAt]
    simp only [Option.map_some, Option.some.injEq]
    rw [rows_pairs block.2.2.1, instrs, filter_pairs]
    rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, edit.current_blocks, List.getElem?_set] at replacedAt
    split at replacedAt
    · rename_i same
      split at replacedAt
      · cases Option.some.inj replacedAt
        have oldAt := edit.oldAt
        rw [same, hc] at oldAt
        cases Option.some.inj oldAt
        simp only [alloc.vec.Vec.set_val_eq]
        obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
        exact set_pairs edit.originalAt (by rw [shape]; rfl) rfl
      · cases replacedAt
    · rw [hc] at replacedAt
      cases Option.some.inj replacedAt
      rfl

end BeamcProofs.Opt.Extracted.Sroa
