import BeamcProofs.Opt.Extracted.SinkVerified
/-
  The reads of a moved box stay put until it is inserted.

  Between its source position and the front of its destination, a source
  run executes the rest of the source block and the one edge into the
  destination. In a function whose definitions are unique and whose reads
  are in scope, neither writes an operand of the box: its definition comes
  before the box, and the destination, dominated by the source, cannot
  define it either. The other boxes inserted in front of it define values
  used only in the destination, which the box does not read.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- Every value of a function is defined once. -/
def UniqueDefs (g : ssa.SsaFunction) : Prop := (g.blocks.val.flatMap verifierBlockDefinitions).Nodup

theorem Defines.site {g : ssa.SsaFunction} {v : ssa.ValId} {b : Nat} {p : Option Nat}
    (defines : Defines g v b p) :
    ReferenceWriteSite g 0 v (blockPc g 0 b + (match p with | none => 0 | some k => k + 1)) := by
  cases p with
  | none =>
    obtain ⟨blk, atB, member⟩ := defines
    exact ⟨b, 0, blk, blk.params.val, atB, rfl, member, rfl⟩
  | some k =>
    obtain ⟨blk, x, atB, atK, member⟩ := defines
    refine ⟨b, k + 1, blk, verifierDestinations x, atB, ?_, member, rfl⟩
    change (blk.params.val :: blk.instrs.val.map verifierDestinations)[k + 1]? = some _
    simp [atK]

/-- A value with unique definitions has one defining site. -/
theorem Defines.unique {g : ssa.SsaFunction} (unique : UniqueDefs g) {v : ssa.ValId} {b b' : Nat}
    {p p' : Option Nat} (first : Defines g v b p) (second : Defines g v b' p') : b = b' ∧ p = p' := by
  have same := ReferenceWriteSite.unique unique first.site second.site
  have widthOf {b : Nat} {p : Option Nat} (defines : Defines g v b p) :
      ∃ (inside : b < g.blocks.val.length),
        (match p with | none => 0 | some k => k + 1) ≤ (g.blocks.val[b]'inside).instrs.val.length := by
    cases p with
    | none =>
      obtain ⟨blk, atB, _⟩ := defines
      exact ⟨(List.getElem?_eq_some_iff.mp atB).1, Nat.zero_le _⟩
    | some k =>
      obtain ⟨blk, x, atB, atK, _⟩ := defines
      obtain ⟨inside, blkIs⟩ := List.getElem?_eq_some_iff.mp atB
      refine ⟨inside, ?_⟩
      rw [blkIs]
      exact (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨inside, within⟩ := widthOf first
  obtain ⟨inside', within'⟩ := widthOf second
  obtain ⟨sameRow, sameOffset⟩ := position_eq g 0 inside inside' within within' same
  refine ⟨sameRow, ?_⟩
  cases p <;> cases p' <;> simp at sameOffset ⊢
  omega

/-! ### A sweep keeps every definition -/

theorem flatMap_set_perm {α β : Type} (h : α → List β) {l : List α} {t : Nat} {a b : α} (at_ : l[t]? = some a) :
    ((l.set t b).flatMap h ++ h a).Perm (l.flatMap h ++ h b) := by
  classical
  induction l generalizing t with
  | nil => simp at at_
  | cons x rest ih =>
    rw [List.perm_iff_count]
    intro y
    cases t with
    | zero =>
      simp at at_
      subst at_
      simp only [List.set_cons_zero, List.flatMap_cons, List.count_append]
      omega
    | succ t =>
      simp only [List.getElem?_cons_succ] at at_
      have := List.perm_iff_count.mp (ih at_) y
      simp only [List.set_cons_succ, List.flatMap_cons, List.count_append] at this ⊢
      omega

theorem flatMap_append_perm {α β : Type} (a b : α → List β) (l : List α) :
    (l.flatMap fun x => a x ++ b x).Perm (l.flatMap a ++ l.flatMap b) := by
  classical
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.perm_iff_count]
    intro y
    have := List.perm_iff_count.mp ih y
    simp only [List.flatMap_cons, List.count_append] at this ⊢
    omega

/-- The instructions held in a list of buckets. -/
def bucketItems (buckets : Buckets) : List ssa.SsaInstr := buckets.val.flatMap (·.val)

theorem Routed.perm {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (routed : Routed f indeg site b old start cursor finish) (within : cursor ≤ old.val.length) :
    (bucketItems finish.1 ++ finish.2.2.val).Perm (bucketItems start.1 ++ start.2.2.val ++ old.val.take cursor) := by
  classical
  induction routed with
  | initial => simp
  | @next k previous after prior action ih =>
    have inside : k.val < old.val.length := by omega
    have taken : old.val.take (k.val + 1) = old.val.take k.val ++ [old.val[k.val]] :=
      List.take_succ_eq_append_getElem inside
    have previousPerm := List.perm_iff_count.mp (ih (by omega))
    rw [taken, List.perm_iff_count]
    intro y
    have counted := previousPerm y
    cases action with
    | kept _ source contents =>
      have instr := (List.getElem?_eq_some_iff.mp source).2
      simp only [List.count_append] at counted ⊢
      rw [contents, List.count_append, instr]
      omega
    | @queued _ _ _ _ instr target prefixRow resultRow _ _ source oldRow contents _ =>
      have instrIs := (List.getElem?_eq_some_iff.mp source).2
      have moved := List.perm_iff_count.mp (flatMap_set_perm (fun row : Instructions => row.val) oldRow
        (b := resultRow)) y
      unfold bucketItems at counted ⊢
      simp only [alloc.vec.Vec.set_val_eq, List.count_append] at counted moved ⊢
      rw [contents, List.count_append] at moved
      rw [instrIs]
      omega

theorem SourceScan.perm {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {cursor : Nat} (scanned : SourceScan f indeg site start cursor finish) :
    (bucketItems finish.2.1 ++ finish.1.val.flatMap (·.instrs.val)).Perm
      (bucketItems start.2.1 ++ start.1.val.flatMap (·.instrs.val)) := by
  classical
  induction scanned with
  | initial => exact .refl _
  | @next b previous after queued queuedAfter count countAfter prior edit ih =>
    rw [List.perm_iff_count]
    intro y
    have counted := List.perm_iff_count.mp ih y
    have routed := List.perm_iff_count.mp (edit.partitioned.perm (Nat.le_refl _)) y
    have rows := List.perm_iff_count.mp (flatMap_set_perm (fun row : ssa.SsaBlock => row.instrs.val) edit.source
      (b := { edit.old with instrs := edit.retained })) y
    simp only [List.count_append, List.take_length] at counted routed rows ⊢
    rw [edit.updated, alloc.vec.Vec.set_val_eq]
    have empty : (alloc.vec.Vec.with_capacity ssa.SsaInstr edit.old.instrs.len).val = [] := rfl
    rw [empty] at routed
    simp only [List.count_nil, Nat.add_zero] at routed
    omega

theorem flatMap_pointwise_perm {α β γ δ : Type} (fa : α → List δ) (fb : β → List δ) (fc : γ → List δ)
    (xs : List α) (ys : List β) (zs : List γ) (lengthB : ys.length = xs.length) (lengthC : zs.length = xs.length)
    (point : ∀ (j : Nat) a b c, xs[j]? = some a → ys[j]? = some b → zs[j]? = some c → (fa a).Perm (fb b ++ fc c)) :
    (xs.flatMap fa).Perm (ys.flatMap fb ++ zs.flatMap fc) := by
  classical
  induction xs generalizing ys zs with
  | nil =>
    rw [List.length_eq_zero_iff.mp lengthB, List.length_eq_zero_iff.mp lengthC]
    simp
  | cons a rest ih =>
    cases ys with
    | nil => simp at lengthB
    | cons b ys =>
      cases zs with
      | nil => simp at lengthC
      | cons c zs =>
        rw [List.perm_iff_count]
        intro y
        have head := List.perm_iff_count.mp (point 0 a b c rfl rfl rfl) y
        have tail := List.perm_iff_count.mp (ih ys zs (by simpa using lengthB) (by simpa using lengthC)
          (fun j a b c atA atB atC => point (j + 1) a b c atA atB atC)) y
        simp only [List.flatMap_cons, List.count_append] at head tail ⊢
        omega

/-- A sweep only regroups the instructions of a function. -/
theorem Sweep.perm {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves) :
    (after.blocks.val.flatMap (·.instrs.val)).Perm (before.blocks.val.flatMap (·.instrs.val)) := by
  have scanned := sweep.scanned.perm
  simp only at scanned
  have empty : bucketItems sweep.initial = [] := by
    unfold bucketItems
    rw [sweep.empty]
    simp [alloc.vec.Vec.new]
  rw [empty, List.nil_append] at scanned
  have keptLength : sweep.keep.val.length = before.blocks.val.length := sweep.scanned.row_count
  have queuedLength : sweep.queued.val.length = before.blocks.val.length := by
    rw [sweep.scanned.bucket_count, sweep.empty, List.length_replicate]
  have afterLength : after.blocks.val.length = before.blocks.val.length :=
    (destination_scan sweep.inserted).1.trans keptLength
  refine List.Perm.trans ?_ scanned
  apply flatMap_pointwise_perm _ _ _ _ _ _ (queuedLength.trans afterLength.symm)
    (keptLength.trans afterLength.symm)
  intro j installed prefixRow kept installedAt queuedAt keptAt
  have inside : j < before.blocks.val.length := by
    rw [← afterLength]; exact (List.getElem?_eq_some_iff.mp installedAt).1
  obtain ⟨kept', prefixRow', installed', keptAt', queuedAt', installedAt', _, contents⟩ :=
    sweep.destination j inside
  cases Option.some.inj (keptAt.symm.trans keptAt')
  cases Option.some.inj (queuedAt.symm.trans queuedAt')
  cases Option.some.inj (installedAt.symm.trans installedAt')
  rw [contents]

/-- **A sweep keeps every definition unique.** -/
theorem Sweep.uniqueDefs {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
    (unique : UniqueDefs before) : UniqueDefs after := by
  unfold UniqueDefs at unique ⊢
  have split (g : ssa.SsaFunction) : (g.blocks.val.flatMap verifierBlockDefinitions).Perm
      (g.blocks.val.flatMap (·.params.val) ++ (g.blocks.val.flatMap (·.instrs.val)).flatMap verifierDestinations) := by
    rw [List.flatMap_assoc]
    exact flatMap_append_perm _ _ _
  have sameParams : after.blocks.val.flatMap (·.params.val) = before.blocks.val.flatMap (·.params.val) := by
    have control := sweep.control_eq
    unfold SinkLayout.control at control
    have := congrArg (List.flatMap fun row : ssa.BlockId × alloc.vec.Vec ssa.ValId × ssa.SsaTerm => row.2.1.val)
      control
    simpa [List.flatMap_map] using this
  refine ((split after).trans ?_).nodup_iff.mpr ((split before).nodup_iff.mp unique)
  rw [sameParams]
  exact (sweep.perm.flatMap_right _).append_left _

/-! ### The operands of a moved box -/

section Moves

variable {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
include sweep

/-- An instruction inserted into a row is a box whose result has that row as
its one recorded use block. -/
theorem Sweep.inserted_use_block {target index : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr) :
    ∃ (dst : ssa.ValId) (u : U32), Movable instr dst ∧ sweep.site.val[dst.val]? = some u ∧
      u.val ≠ manyBlocks ∧ u.val = target := by
  obtain ⟨sourceBlock, original, snapshot, originalAt, _, ⟨origin⟩⟩ := sweep.inserted_origin bucket inserted
  obtain ⟨instr', dst, u, read, isMovable, recorded, _, notMany, targetIs⟩ :=
    chosen_use_block origin.placed origin.decision
  have readAt : original.instrs.val[origin.index.val]? = some instr' := by simpa using read
  rw [origin.instruction] at readAt
  cases Option.some.inj readAt
  rw [BeamcProofs.Ssa.deref_val] at recorded
  refine ⟨dst, u, isMovable, recorded, notMany, ?_⟩
  rw [← origin.targetIndex, targetIs, BeamcProofs.Ssa.cast_usize]

/-- **The operands of a moved box stay put.** Every operand of a box
inserted in front of a reached row is defined neither later in its source
row, nor by a parameter of the row, nor by another box inserted there. -/
theorem Sweep.move_reads (bound : before.blocks.val.length < 2 ^ 32) (unique : UniqueDefs before)
    (inScope : Scoped before) {target index : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr)
    (reached : Reach before target) :
    ∃ (bs ks : Nat) (original : ssa.SsaBlock), before.blocks.val[bs]? = some original ∧
      original.instrs.val[ks]? = some instr ∧ target ≠ bs ∧ (∀ x, BlockEdge before x target → x = bs) ∧
      ∀ (us : alloc.vec.Vec ssa.ValId), opt.ir.instr_uses instr (alloc.vec.Vec.new ssa.ValId) = ok us →
        ∀ v ∈ us.val,
          (∀ (k' : Nat) y, ks < k' → original.instrs.val[k']? = some y → v ∉ verifierDestinations y) ∧
          (∀ blkD, before.blocks.val[target]? = some blkD → v ∉ blkD.params.val) ∧
          (∀ (j : Nat) y, prefixRow.val[j]? = some y → v ∉ verifierDestinations y) := by
  obtain ⟨bs, ks, original, _, originalAt, atKs, _, nonentry, distinct, onlyPred⟩ :=
    sweep.inserted_source bucket inserted
  have reachedS := reach_of_unique_pred nonentry onlyPred reached
  have dominates := dom_of_unique_pred nonentry onlyPred
  refine ⟨bs, ks, original, originalAt, atKs, distinct, onlyPred, fun us listed v member => ?_⟩
  obtain ⟨b', p, defines, relation⟩ := inScope bs original originalAt reachedS ks instr us atKs listed v member
  have used : UsedIn before v bs := ⟨original, originalAt, .inl ⟨ks, instr, us, atKs, listed, member⟩⟩
  refine ⟨fun k' y later atY isDest => ?_, fun blkD atD isParam => ?_, fun j y atJ isDest => ?_⟩
  · obtain ⟨sameBlock, sameSite⟩ := defines.unique unique (show Defines before v bs (some k') from ⟨original, y, originalAt, atY, isDest⟩)
    subst sameBlock sameSite
    rcases relation with ⟨_, earlier⟩ | ⟨different, _⟩
    · have := earlier k' rfl
      omega
    · exact different rfl
  · obtain ⟨sameBlock, sameSite⟩ := defines.unique unique (show Defines before v target none from ⟨blkD, atD, isParam⟩)
    subst sameBlock sameSite
    rcases relation with ⟨same, _⟩ | ⟨_, backwards⟩
    · exact distinct same
    · exact distinct (dom_antisymm reachedS backwards dominates)
  · obtain ⟨dst, u, isMovable, recorded, notMany, uIs⟩ := sweep.inserted_use_block bucket atJ
    rw [isMovable.dests] at isDest
    have vIs : v = dst := List.mem_singleton.mp isDest
    subst vIs
    have here := use_block_holds_uses bound sweep.uses recorded notMany used
    exact distinct (uIs.symm.trans here.symm)

end Moves

theorem Sweeps.uniqueDefs {start g : ssa.SsaFunction} {count : U32} (history : Sweeps start g count)
    (unique : UniqueDefs start) : UniqueDefs g := by
  induction history with
  | initial => exact unique
  | next _ sweep _ ih => exact sweep.uniqueDefs ih

/-- **Production moves read stably.** In every sweep along the actual history
of `sink_boxes` on a verified function of a lowered program, the operands of
each box inserted in front of a reached row are defined neither later in its
source row, nor by a parameter of the row, nor by another inserted box. -/
theorem sink_boxes_move_reads {input : ssa.SsaProgram} {external : Exports} {source : Program}
    {f : ssa.SsaFunction} (member : f ∈ input.functions.val)
    (lowered : CoreToFullSsa.program input external = some source)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {g g' : ssa.SsaFunction} {count moves : U32} (history : Sweeps f g count) (sweep : Sweep g g' moves)
    {target index : Nat} {prefixRow : Instructions} {instr : ssa.SsaInstr}
    (bucket : sweep.queued.val[target]? = some prefixRow) (inserted : prefixRow.val[index]? = some instr)
    (reached : Reach g target) :
    ∃ (bs ks : Nat) (original : ssa.SsaBlock), g.blocks.val[bs]? = some original ∧
      original.instrs.val[ks]? = some instr ∧ target ≠ bs ∧ (∀ x, BlockEdge g x target → x = bs) ∧
      ∀ (us : alloc.vec.Vec ssa.ValId), opt.ir.instr_uses instr (alloc.vec.Vec.new ssa.ValId) = ok us →
        ∀ v ∈ us.val,
          (∀ (k' : Nat) y, ks < k' → original.instrs.val[k']? = some y → v ∉ verifierDestinations y) ∧
          (∀ blkD, g.blocks.val[target]? = some blkD → v ∉ blkD.params.val) ∧
          (∀ (j : Nat) y, prefixRow.val[j]? = some y → v ∉ verifierDestinations y) := by
  obtain ⟨base, code, _, _⟩ := linked_reference_function lowered member
  have startBound := BeamcProofs.Ssa.verify_code_blocks_bound accepted
  obtain ⟨bound, inScope⟩ := history.scoped startBound (verified_scoped code accepted fits edgesFit)
  have unique := history.uniqueDefs (verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits)
  exact sweep.move_reads bound unique inScope bucket inserted reached

end BeamcProofs.Opt.Extracted.SinkLayout
