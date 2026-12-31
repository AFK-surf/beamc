import BeamcProofs.Opt.Extracted.SinkPreds
import BeamcProofs.Opt.Extracted.SinkCode
/-
  Definitions stay in scope across sink sweeps.

  At the level of blocks, a value read at a position is defined earlier in
  the same block, or in a block that dominates it. The control flow between
  blocks does not change in a sweep. A moved instruction lands at the front
  of the one successor whose only predecessor is its block, which that block
  dominates, and every read of its result is in that successor. So a sweep
  keeps every read in scope.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (Compaction.compact Compaction.position)
open BeamcProofs.Opt.FullPassSound.Gvn (PathAvoids DominatesFrom strict_dominator_prefix verifierDestinations)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets)

/-- A block-level edge: a side exit or a terminator arm. -/
def BlockEdge (g : ssa.SsaFunction) (x y : Nat) : Prop :=
  ∃ blk, g.blocks.val[x]? = some blk ∧ y ∈ blockTargets blk

/-- A block reached from the entry. -/
def Reach (g : ssa.SsaFunction) (y : Nat) : Prop := Relation.ReflTransGen (BlockEdge g) 0 y

/-- Block-level dominance from the entry. -/
def Dom (g : ssa.SsaFunction) (a y : Nat) : Prop := DominatesFrom (BlockEdge g) 0 a y

/-- A value defined by the parameters of a block, or at an instruction. -/
def Defines (g : ssa.SsaFunction) (v : ssa.ValId) (b : Nat) : Option Nat → Prop
  | none => ∃ blk, g.blocks.val[b]? = some blk ∧ v ∈ blk.params.val
  | some k => ∃ blk x, g.blocks.val[b]? = some blk ∧ blk.instrs.val[k]? = some x ∧ v ∈ verifierDestinations x

/-- A definition of the value before a position: earlier in the block, or
in a block that dominates it. -/
def DefBefore (g : ssa.SsaFunction) (v : ssa.ValId) (b k : Nat) : Prop :=
  ∃ b' p, Defines g v b' p ∧ ((b' = b ∧ ∀ k', p = some k' → k' < k) ∨ (b' ≠ b ∧ Dom g b' b))

/-- Every instruction read in a reached block has a definition before it. -/
def Scoped (g : ssa.SsaFunction) : Prop :=
  ∀ b blk, g.blocks.val[b]? = some blk → Reach g b →
    ∀ (k : Nat) (x : ssa.SsaInstr) (us : alloc.vec.Vec ssa.ValId), blk.instrs.val[k]? = some x →
      opt.ir.instr_uses x (alloc.vec.Vec.new ssa.ValId) = ok us → ∀ v ∈ us.val, DefBefore g v b k

section Dominance

variable {g : ssa.SsaFunction}

theorem dom_antisymm {a y : Nat} (reached : Reach g y) (forward : Dom g a y) (backward : Dom g y a) :
    a = y := by
  by_contra different
  have avoids := strict_dominator_prefix different reached forward
  rcases backward with root | blocked
  · rcases forward with root' | blocked'
    · exact different (root'.trans root.symm)
    · exact blocked' (root ▸ (Relation.ReflTransGen.refl : PathAvoids (BlockEdge g) a 0 0))
  · exact blocked avoids

/-- A block entered only from one other block is dominated by it. -/
theorem dom_of_unique_pred {s b : Nat} (nonentry : b ≠ 0)
    (unique : ∀ x, BlockEdge g x b → x = s) : Dom g s b := by
  by_cases root : s = 0
  · exact .inl root
  refine .inr fun avoids => ?_
  rcases Relation.ReflTransGen.cases_tail avoids with same | ⟨x, before, step, last⟩
  · exact nonentry same
  · have := unique x step
    subst this
    rcases Relation.ReflTransGen.cases_tail before with same | ⟨x', _, _, notS⟩
    · exact root same
    · exact notS rfl

/-- A block entered only from one other block is reached through it. -/
theorem reach_of_unique_pred {s b : Nat} (nonentry : b ≠ 0)
    (unique : ∀ x, BlockEdge g x b → x = s) (reached : Reach g b) : Reach g s := by
  rcases Relation.ReflTransGen.cases_tail reached with same | ⟨x, before, step⟩
  · exact (nonentry same).elim
  · rw [← unique x step]
    exact before

end Dominance

theorem position_mono (keep : Nat → Bool) {k k' : Nat} (le : k ≤ k') :
    Compaction.position keep k ≤ Compaction.position keep k' := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [BeamcProofs.Opt.FullPassSound.Compaction.position_next]
    omega

theorem position_strict (keep : Nat → Bool) {k k' : Nat} (kept : keep k = true) (lt : k < k') :
    Compaction.position keep k < Compaction.position keep k' := by
  have next := BeamcProofs.Opt.FullPassSound.Compaction.position_next keep k
  rw [kept] at next
  have := position_mono keep (show k + 1 ≤ k' from lt)
  simp at next
  omega

theorem Movable.no_exit {instr : ssa.SsaInstr} {dst : ssa.ValId} (movable : Movable instr dst) :
    sideExit instr = none := by
  cases movable <;> rfl

theorem filterMap_compact {α β : Type} (pick : α → Option β) (keep : Nat → Bool) (xs : List α)
    (dropped : ∀ i (inside : i < xs.length), keep i = false → pick (xs[i]) = none) :
    (Compaction.compact keep xs).filterMap pick = xs.filterMap pick := by
  induction xs generalizing keep with
  | nil => rfl
  | cons head tail ih =>
    simp only [Compaction.compact]
    have rest := ih (fun i => keep (i + 1)) (fun i inside off => dropped (i + 1) (by simp; omega) off)
    by_cases first : keep 0
    · simp [first, List.filterMap_cons, rest]
    · have none := dropped 0 (by simp) (by simpa using first)
      simp only [first, Bool.false_eq_true, ite_false, rest, List.filterMap_cons]
      simp at none
      simp [none]

section Sweep

variable {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
include sweep

/-- An instruction moved into a row comes from the one predecessor of that
row, which is not the entry. -/
theorem Sweep.inserted_source {target index : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr) :
    ∃ (bs ks : Nat) (original : ssa.SsaBlock) (dst : ssa.ValId),
      before.blocks.val[bs]? = some original ∧ original.instrs.val[ks]? = some instr ∧ Movable instr dst ∧
      target ≠ 0 ∧ target ≠ bs ∧ (∀ x, BlockEdge before x target → x = bs) := by
  obtain ⟨sourceBlock, original, snapshot, originalAt, sameTerm, ⟨origin⟩⟩ :=
    sweep.inserted_origin bucket inserted
  obtain ⟨instr', dst, _, read, isMovable, _, _, onlyPred⟩ := chosen origin.placed origin.decision
  have readAt : original.instrs.val[origin.index.val]? = some instr' := by simpa using read
  rw [origin.instruction] at readAt
  cases Option.some.inj readAt
  have snapTerm : (({ before with blocks := snapshot } : ssa.SsaFunction).blocks.val[sourceBlock.val]?).map
      ssa.SsaBlock.term = (before.blocks.val[sourceBlock.val]?).map ssa.SsaBlock.term := by
    rw [originalAt]
    simpa using sameTerm
  obtain ⟨distinct, nonentry, others, blkS, sourceAt, _, noExit⟩ :=
    only_pred_unique sweep.incoming onlyPred snapTerm
  have targetIs : origin.destination.val = target := origin.targetIndex
  rw [targetIs] at distinct nonentry others noExit
  refine ⟨sourceBlock.val, origin.index.val, original, dst, originalAt, origin.instruction, isMovable,
    nonentry, distinct, fun x edge => ?_⟩
  obtain ⟨blk, atX, member⟩ := edge
  by_contra different
  exact others x blk atX different member

/-- A sweep keeps the block edges. -/
theorem Sweep.blockEdge : BlockEdge after = BlockEdge before := by
  funext x y
  apply propext
  have sameLength := sweep.sameRows.length
  have sameTargets : ∀ (blk' : ssa.SsaBlock), after.blocks.val[x]? = some blk' →
      ∃ blk, before.blocks.val[x]? = some blk ∧ blockTargets blk' = blockTargets blk := by
    intro blk' atX
    have inside : x < before.blocks.val.length := by
      rw [← sameLength]; exact (List.getElem?_eq_some_iff.mp atX).1
    obtain ⟨old, oldAt⟩ : ∃ old, before.blocks.val[x]? = some old := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨keep, prefixRow, installed, queuedAt, installedAt, shape, contents, moved⟩ :=
      sweep.placed_rows oldAt
    cases Option.some.inj (atX.symm.trans installedAt)
    refine ⟨old, oldAt, ?_⟩
    have prefixQuiet : prefixRow.val.filterMap (fun ins => (sideExit ins).map (·.val)) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro ins member
      obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
      obtain ⟨_, _, _, _, _, _, isMovable, _⟩ := sweep.inserted_source queuedAt atJ
      simp [isMovable.no_exit]
    have keptQuiet : (Compaction.compact keep old.instrs.val).filterMap (fun ins => (sideExit ins).map (·.val)) =
        old.instrs.val.filterMap (fun ins => (sideExit ins).map (·.val)) := by
      apply filterMap_compact
      intro i inside dropped
      obtain ⟨_, _, _, isMovable, _⟩ := moved i inside dropped
      simp [isMovable.no_exit]
    unfold blockTargets exitTargets
    rw [contents, List.filterMap_append, prefixQuiet, keptQuiet, List.nil_append, shape]
  constructor
  · rintro ⟨blk', atX, member⟩
    obtain ⟨blk, atX', same⟩ := sameTargets blk' atX
    exact ⟨blk, atX', same ▸ member⟩
  · rintro ⟨blk, atX, member⟩
    have inside : x < after.blocks.val.length := by
      rw [sameLength]; exact (List.getElem?_eq_some_iff.mp atX).1
    obtain ⟨blk', atX'⟩ : ∃ blk', after.blocks.val[x]? = some blk' := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨blk'', atX'', same⟩ := sameTargets blk' atX'
    cases Option.some.inj (atX.symm.trans atX'')
    exact ⟨blk', atX', same.symm ▸ member⟩

end Sweep

theorem Movable.dests {instr : ssa.SsaInstr} {dst : ssa.ValId} (movable : Movable instr dst) :
    verifierDestinations instr = [dst] := by
  cases movable with
  | box => rfl
  | float one => simp [verifierDestinations, one]
  | position one => simp [verifierDestinations, one]

section Keep

variable {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)

/-- The kept bits of a row, as chosen once for the sweep. -/
noncomputable def Sweep.keepOf (j : Nat) : Nat → Bool := by
  classical
  exact if found : ∃ old, before.blocks.val[j]? = some old then (sweep.placed_rows found.choose_spec).choose
    else fun _ => true

theorem Sweep.keepOf_spec {j : Nat} {old : ssa.SsaBlock} (original : before.blocks.val[j]? = some old) :
    ∃ (prefixRow : Instructions) (installed : ssa.SsaBlock),
      sweep.queued.val[j]? = some prefixRow ∧ after.blocks.val[j]? = some installed ∧
      installed = { old with instrs := installed.instrs } ∧
      installed.instrs.val = prefixRow.val ++ Compaction.compact (sweep.keepOf j) old.instrs.val ∧
      ∀ k (inside : k < old.instrs.val.length), sweep.keepOf j k = false →
        ∃ (dst : ssa.ValId) (u : U32) (row : Instructions),
        Movable (old.instrs.val[k]) dst ∧ sweep.site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧
        u.val ≠ manyBlocks ∧ u.val ≠ j ∧ sweep.queued.val[u.val]? = some row ∧ old.instrs.val[k] ∈ row.val := by
  classical
  have found : ∃ old, before.blocks.val[j]? = some old := ⟨old, original⟩
  have chosenOld : found.choose = old := Option.some.inj (found.choose_spec.symm.trans original)
  have spec := (sweep.placed_rows found.choose_spec).choose_spec
  have keepIs : sweep.keepOf j = (sweep.placed_rows found.choose_spec).choose := by
    unfold Sweep.keepOf
    exact dif_pos found
  rw [← keepIs, chosenOld] at spec
  exact spec

/-- Where the definition at an input instruction lands: in place, after the
moved-in prefix, or at the front of the one block that uses its result. -/
theorem Sweep.definition_lands (bound : before.blocks.val.length < 2 ^ 32) {v : ssa.ValId} {b' kw : Nat}
    (defines : Defines before v b' (some kw)) {bu : Nat} (used : UsedIn before v bu) :
    (sweep.keepOf b' kw = true ∧ ∃ prefixRow : Instructions, sweep.queued.val[b']? = some prefixRow ∧
        Defines after v b' (some (prefixRow.val.length + Compaction.position (sweep.keepOf b') kw))) ∨
      (sweep.keepOf b' kw = false ∧ bu ≠ b' ∧ ∃ (prefixRow : Instructions) (jj : Nat),
        sweep.queued.val[bu]? = some prefixRow ∧ jj < prefixRow.val.length ∧ Defines after v bu (some jj)) := by
  obtain ⟨old, y, oldAt, atKw, defined⟩ := defines
  obtain ⟨prefixRow, installed, queuedAt, installedAt, shape, contents, moved⟩ := sweep.keepOf_spec oldAt
  have kwInside := (List.getElem?_eq_some_iff.mp atKw).1
  cases kept : sweep.keepOf b' kw with
  | true =>
    refine .inl ⟨rfl, prefixRow, queuedAt, installed, y, installedAt, ?_, defined⟩
    rw [contents, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [BeamcProofs.Opt.FullPassSound.Compaction.compact_lookup _ _ _ kept, atKw]
  | false =>
    obtain ⟨dst, u, row, isMovable, recorded, _, notMany, away, rowAt, member⟩ := moved kw kwInside kept
    have yIs : old.instrs.val[kw] = y := (List.getElem?_eq_some_iff.mp atKw).2
    rw [yIs] at isMovable member
    rw [isMovable.dests] at defined
    have vIs : v = dst := List.mem_singleton.mp defined
    subst vIs
    have usedHere := use_block_holds_uses bound sweep.uses recorded notMany used
    subst usedHere
    refine .inr ⟨rfl, away, row, ?_⟩
    obtain ⟨jj, atJj⟩ := List.getElem?_of_mem member
    have jjInside := (List.getElem?_eq_some_iff.mp atJj).1
    have uInside : u.val < before.blocks.val.length := by
      have := (List.getElem?_eq_some_iff.mp rowAt).1
      rw [sweep.scanned.bucket_count, sweep.empty, List.length_replicate] at this
      exact this
    obtain ⟨oldU, oldUAt⟩ : ∃ o, before.blocks.val[u.val]? = some o := ⟨_, List.getElem?_eq_getElem uInside⟩
    obtain ⟨prefixU, installedU, queuedU, installedUAt, _, contentsU, _⟩ := sweep.keepOf_spec oldUAt
    cases Option.some.inj (rowAt.symm.trans queuedU)
    refine ⟨jj, rowAt, jjInside, installedU, y, installedUAt, ?_, by rw [isMovable.dests]; simp⟩
    rw [contentsU, List.getElem?_append_left jjInside, atJj]

end Keep

section Scope

variable {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
include sweep

theorem Sweep.dom_eq : Dom after = Dom before := by
  unfold Dom
  rw [sweep.blockEdge]

theorem Sweep.reach_eq : Reach after = Reach before := by
  unfold Reach
  rw [sweep.blockEdge]

theorem Sweep.params_defines {v : ssa.ValId} {b : Nat} (defines : Defines before v b none) :
    Defines after v b none := by
  obtain ⟨blk, atB, member⟩ := defines
  have params := sweep.sameRows.params b
  rw [atB] at params
  cases atB' : after.blocks.val[b]? with
  | none => rw [atB'] at params; cases params
  | some blk' =>
    rw [atB'] at params
    exact ⟨blk', atB', by rw [Option.some.inj params]; exact member⟩

/-- A read that stays in its block keeps a definition before it. -/
theorem Sweep.kept_def_before (bound : before.blocks.val.length < 2 ^ 32) {b k : Nat}
    {prefixRow : Instructions} (queuedAt : sweep.queued.val[b]? = some prefixRow) {v : ssa.ValId}
    (used : UsedIn before v b) (earlier : DefBefore before v b k) :
    DefBefore after v b (prefixRow.val.length + Compaction.position (sweep.keepOf b) k) := by
  obtain ⟨b', p, defines, relation⟩ := earlier
  cases p with
  | none =>
    refine ⟨b', none, sweep.params_defines defines, ?_⟩
    rcases relation with ⟨same, _⟩ | ⟨different, dominates⟩
    · exact .inl ⟨same, fun _ none => by cases none⟩
    · exact .inr ⟨different, by rw [sweep.dom_eq]; exact dominates⟩
  | some kw =>
    rcases sweep.definition_lands bound defines used with ⟨kept, prefixRow', queuedAt', landed⟩ |
        ⟨_, away, prefixRow', jj, queuedAt', below, landed⟩
    · refine ⟨b', _, landed, ?_⟩
      rcases relation with ⟨same, before'⟩ | ⟨different, dominates⟩
      · subst same
        cases Option.some.inj (queuedAt'.symm.trans queuedAt)
        refine .inl ⟨rfl, fun k' at_ => ?_⟩
        cases Option.some.inj at_
        have := position_strict (sweep.keepOf b') kept (before' kw rfl)
        omega
      · exact .inr ⟨different, by rw [sweep.dom_eq]; exact dominates⟩
    · cases Option.some.inj (queuedAt'.symm.trans queuedAt)
      exact ⟨b, some jj, landed, .inl ⟨rfl, fun k' at_ => by cases Option.some.inj at_; omega⟩⟩

/-- A read moved into the front of a block keeps a definition before it. -/
theorem Sweep.moved_def_before (bound : before.blocks.val.length < 2 ^ 32) {b bs ks : Nat} (j : Nat)
    (nonentry : b ≠ 0) (distinct : b ≠ bs) (unique : ∀ x, BlockEdge before x b → x = bs)
    (reached : Reach before b) {v : ssa.ValId} (used : UsedIn before v bs) (earlier : DefBefore before v bs ks) :
    DefBefore after v b j := by
  have dominatesB := dom_of_unique_pred nonentry unique
  -- A definition in a block that dominates the source dominates the destination.
  have through {b' : Nat} (dominated : b' = bs ∨ (b' ≠ bs ∧ Dom before b' bs)) : b' ≠ b ∧ Dom after b' b := by
    rw [sweep.dom_eq]
    rcases dominated with same | ⟨different, dominates⟩
    · subst same
      exact ⟨Ne.symm distinct, dominatesB⟩
    · have transitive := DominatesFrom.trans dominates dominatesB
      refine ⟨fun same => ?_, transitive⟩
      subst same
      exact distinct (dom_antisymm reached dominatesB dominates).symm
  obtain ⟨b', p, defines, relation⟩ := earlier
  have dominated : b' = bs ∨ (b' ≠ bs ∧ Dom before b' bs) := by
    rcases relation with ⟨same, _⟩ | ⟨different, dominates⟩
    · exact .inl same
    · exact .inr ⟨different, dominates⟩
  cases p with
  | none => exact ⟨b', none, sweep.params_defines defines, .inr (through dominated)⟩
  | some kw =>
    rcases sweep.definition_lands bound defines used with ⟨_, _, _, landed⟩ | ⟨_, _, _, jj, _, _, landed⟩
    · exact ⟨b', _, landed, .inr (through dominated)⟩
    · exact ⟨bs, some jj, landed, .inr (through (.inl rfl))⟩

end Scope

/-- **A sweep keeps every read in scope.** -/
theorem Sweep.scoped {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
    (bound : before.blocks.val.length < 2 ^ 32) (inScope : Scoped before) : Scoped after := by
  intro b blk' atB reached'
  have reached : Reach before b := by rw [← sweep.reach_eq]; exact reached'
  have inside : b < before.blocks.val.length := by
    rw [← sweep.sameRows.length]; exact (List.getElem?_eq_some_iff.mp atB).1
  obtain ⟨old, oldAt⟩ : ∃ old, before.blocks.val[b]? = some old := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨prefixRow, installed, queuedAt, installedAt, shape, contents, _⟩ := sweep.keepOf_spec oldAt
  cases Option.some.inj (atB.symm.trans installedAt)
  have readsOld := inScope b old oldAt reached
  intro k' x us atK listed v member
  rw [contents] at atK
  by_cases inPrefix : k' < prefixRow.val.length
  · rw [List.getElem?_append_left inPrefix] at atK
    obtain ⟨bs, ks, original, _, originalAt, atKs, _, nonentry, distinct, unique⟩ :=
      sweep.inserted_source queuedAt atK
    have reachedS := reach_of_unique_pred nonentry unique reached
    have earlier := inScope bs original originalAt reachedS ks x us atKs listed v member
    exact sweep.moved_def_before bound k' nonentry distinct unique reached
      ⟨original, originalAt, .inl ⟨ks, x, us, atKs, listed, member⟩⟩ earlier
  · rw [List.getElem?_append_right (by omega)] at atK
    obtain ⟨k, kept, positioned, atOld⟩ :=
      BeamcProofs.Opt.FullPassSound.Compaction.compact_preimage _ _ _ atK
    have earlier := readsOld k x us atOld listed v member
    have moved := sweep.kept_def_before bound queuedAt ⟨old, oldAt, .inl ⟨k, x, us, atOld, listed, member⟩⟩
      earlier
    rw [positioned, Nat.add_sub_cancel' (by omega)] at moved
    exact moved

end BeamcProofs.Opt.Extracted.SinkLayout
