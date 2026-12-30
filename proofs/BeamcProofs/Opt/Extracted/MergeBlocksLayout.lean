import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksScoped
import BeamcProofs.Opt.FullPassSound.Gvn.SubstitutionLayout
/-
  Rows of the production `merge_blocks` scan are chains of source blocks.

  Each live row `r` holds a chain `r = c₀, c₁, …, cₘ` of source blocks: its
  instructions are theirs in order and its terminator is `cₘ`'s. Consecutive
  blocks are linked by the source `Jump` that a splice removed, into a block
  with one recorded incoming edge. Every source block lies in exactly one
  chain, and a row whose chain is empty was emptied by a splice.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open MergeBlocksPreds

/-- The instructions of source block `c`. -/
def sourceInstrs (f : ssa.SsaFunction) (c : Nat) : List ssa.SsaInstr :=
  ((f.blocks.val[c]?).map (·.instrs.val)).getD []

/-- Source block `c` ends in a `Jump` to `d`, the only recorded incoming edge
of a non-entry block. -/
def ChainLink (f : ssa.SsaFunction) (preds : alloc.vec.Vec U32) (c d : Nat) : Prop :=
  ∃ (blk : ssa.SsaBlock) (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
    f.blocks.val[c]? = some blk ∧ blk.term = .Jump target args ∧ target.val = d ∧
      preds.val[d]? = some 1#u32 ∧ d ≠ 0

/-- The shape of the scan rows in terms of source-block chains. -/
structure Spliced (f : ssa.SsaFunction) (preds : alloc.vec.Vec U32)
    (rows : alloc.vec.Vec ssa.SsaBlock) (chains : Nat → List Nat) : Prop where
  length : rows.val.length = f.blocks.val.length
  shape : ∀ (r : Nat) (row : ssa.SsaBlock), rows.val[r]? = some row →
    (chains r = [] ∧ Emptied row) ∨
      ∃ (rest : List Nat) (last : Nat) (lastBlk blk : ssa.SsaBlock),
        chains r = r :: rest ∧ (r :: rest).getLast? = some last ∧
        f.blocks.val[last]? = some lastBlk ∧ row.term = lastBlk.term ∧
        f.blocks.val[r]? = some blk ∧ row.params = blk.params ∧ row.id = blk.id
  instrs : ∀ (r : Nat) (row : ssa.SsaBlock), rows.val[r]? = some row →
    row.instrs.val = (chains r).flatMap (sourceInstrs f)
  links : ∀ r, List.IsChain (ChainLink f preds) (chains r)
  distinct : ∀ r, (chains r).Nodup
  inside : ∀ r c, c ∈ chains r → r < f.blocks.val.length ∧ c < f.blocks.val.length
  cover : ∀ c, c < f.blocks.val.length → ∃ r, c ∈ chains r
  unique : ∀ c r r', c ∈ chains r → c ∈ chains r' → r = r'

/-- The chains before any splice. -/
def initialChains (f : ssa.SsaFunction) (r : Nat) : List Nat :=
  if r < f.blocks.val.length then [r] else []

theorem Spliced.initial (f : ssa.SsaFunction) (preds : alloc.vec.Vec U32) :
    Spliced f preds f.blocks (initialChains f) := by
  refine ⟨rfl, fun r row atRow => ?_, fun r row atRow => ?_, fun r => ?_, fun r => ?_,
    fun r c member => ?_, fun c inside => ⟨c, by simp [initialChains, inside]⟩,
    fun c r r' first second => ?_⟩
  · have inside := (List.getElem?_eq_some_iff.mp atRow).1
    exact .inr ⟨[], r, row, row, by simp [initialChains, inside], rfl, atRow, rfl, atRow, rfl, rfl⟩
  · obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp atRow
    simp [initialChains, inside, sourceInstrs, same]
  · unfold initialChains; split <;> simp
  · unfold initialChains; split <;> simp
  · unfold initialChains at member
    split at member
    · rename_i inside
      simp at member; subst member; exact ⟨inside, inside⟩
    · simp at member
  · unfold initialChains at first second
    split at first <;> split at second <;> simp_all

/-! ### Splices keep the chain shape -/

/-- A non-head member of a chain has a predecessor in it. -/
theorem predecessor_in_chain {R : Nat → Nat → Prop} {head c : Nat} {rest : List Nat}
    (chain : List.IsChain R (head :: rest)) (member : c ∈ rest) :
    ∃ (l₁ : List Nat) (p : Nat) (l₂ : List Nat), head :: rest = l₁ ++ p :: c :: l₂ ∧ R p c := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem member
  have nonempty : head :: s ≠ [] := List.cons_ne_nil _ _
  have split : head :: (s ++ c :: t) =
      (head :: s).dropLast ++ (head :: s).getLast nonempty :: c :: t := by
    have whole := List.dropLast_append_getLast nonempty
    calc head :: (s ++ c :: t) = (head :: s) ++ c :: t := rfl
      _ = ((head :: s).dropLast ++ [(head :: s).getLast nonempty]) ++ c :: t := by rw [whole]
      _ = _ := by simp
  exact ⟨_, _, t, split, List.isChain_iff_forall_rel_of_append_cons_cons.mp chain split⟩

/-- In a duplicate-free list, the last element is followed by nothing. -/
private theorem last_not_followed {l l₁ l₂ : List Nat} {o c : Nat}
    (distinct : l.Nodup) (split : l = l₁ ++ o :: c :: l₂) (last : l.getLast? = some o) : False := by
  subst split
  have lastTail : (l₁ ++ o :: c :: l₂).getLast? = (c :: l₂).getLast? := by
    rw [show l₁ ++ o :: c :: l₂ = (l₁ ++ [o]) ++ (c :: l₂) by simp, List.getLast?_append_of_ne_nil _ (by simp)]
  rw [lastTail] at last
  have inTail : o ∈ c :: l₂ := List.mem_of_getLast? last
  have parts := List.nodup_append.mp (show (l₁ ++ [o] ++ c :: l₂).Nodup by simpa using distinct)
  exact parts.2.2 o (by simp) o inTail rfl

private theorem rows_same_length {before after : List ssa.SsaBlock} {a b : Nat}
    (aInside : a < before.length) (bInside : b < before.length)
    (aAfter : a < after.length) (bAfter : b < after.length)
    (other : ∀ j, a ≠ j → b ≠ j → after[j]? = before[j]?) : after.length = before.length := by
  apply Nat.le_antisymm
  · by_contra longer
    have := other before.length (by omega) (by omega)
    rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem (by omega)] at this
    cases this
  · by_contra shorter
    have := other after.length (by omega) (by omega)
    rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_getElem (by omega)] at this
    cases this

/-- The chains after splicing row `b` into row `a`. -/
def spliceChains (chains : Nat → List Nat) (a b : Nat) (r : Nat) : List Nat :=
  if r = a then chains a ++ chains b else if r = b then [] else chains r

/-- Both rows of a splice are live chains: the predecessor ends in the
`Jump` to the successor, and the successor is not yet emptied. -/
theorem Spliced.join_rows {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count)
    {before after : alloc.vec.Vec ssa.SsaBlock} {a : Usize}
    {oldTable newTable : alloc.vec.Vec ssa.ValId} {chains : Nat → List Nat}
    (held : Spliced f plan.preds before chains)
    (edit : MergeBlocks.Join before after a oldTable newTable)
    (oneIncoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    ∃ (restA : List Nat) (o : Nat) (blkO blkA : ssa.SsaBlock) (restB : List Nat) (lastIdx : Nat)
      (blkL blkB : ssa.SsaBlock),
      chains a.val = a.val :: restA ∧ (a.val :: restA).getLast? = some o ∧
      f.blocks.val[o]? = some blkO ∧ edit.predecessor.term = blkO.term ∧
      f.blocks.val[a.val]? = some blkA ∧ edit.predecessor.params = blkA.params ∧
      edit.predecessor.id = blkA.id ∧
      chains edit.b.val = edit.b.val :: restB ∧ (edit.b.val :: restB).getLast? = some lastIdx ∧
      f.blocks.val[lastIdx]? = some blkL ∧ edit.successor.term = blkL.term ∧
      f.blocks.val[edit.b.val]? = some blkB ∧ edit.successor.params = blkB.params ∧
      edit.successor.id = blkB.id := by
  have bInside := (List.getElem?_eq_some_iff.mp edit.beforeSucc).1
  -- The predecessor row is a live chain ending in a `Jump` to `b`.
  obtain ⟨restA, o, blkO, blkA, chainA, lastA, atO, termA, atA, paramsA, idA⟩ :
      ∃ (restA : List Nat) (o : Nat) (blkO blkA : ssa.SsaBlock),
        chains a.val = a.val :: restA ∧ (a.val :: restA).getLast? = some o ∧
        f.blocks.val[o]? = some blkO ∧ edit.predecessor.term = blkO.term ∧
        f.blocks.val[a.val]? = some blkA ∧ edit.predecessor.params = blkA.params ∧
        edit.predecessor.id = blkA.id := by
    rcases held.shape _ _ edit.beforePred with ⟨_, emptied⟩ | found
    · have := emptied.2; rw [edit.jump] at this; cases this
    · exact found
  have jumpO : blkO.term = .Jump (UScalar.cast .U32 edit.b) edit.args := termA ▸ edit.jump
  have hb : edit.b.val < plan.preds.val.length := (List.getElem?_eq_some_iff.mp oneIncoming).1
  have one : (plan.preds.val[edit.b.val]'hb).val = 1 := by
    rw [(List.getElem?_eq_some_iff.mp oneIncoming).2]; rfl
  have armO : edit.b.val ∈ armTargets blkO.term := by
    rw [jumpO, armTargets_jump, edit.indexVal]; exact List.mem_singleton_self _
  obtain ⟨others, _, _⟩ := single_incoming plan.predCounts hb one atO armO
  have oInA : o ∈ chains a.val := chainA ▸ List.mem_of_getLast? lastA
  -- The successor row is live.
  obtain ⟨restB, lastIdx, blkL, blkB, chainB, lastB, atL, termB, atB, paramsB, idB⟩ :
      ∃ (restB : List Nat) (lastIdx : Nat) (blkL blkB : ssa.SsaBlock),
        chains edit.b.val = edit.b.val :: restB ∧ (edit.b.val :: restB).getLast? = some lastIdx ∧
        f.blocks.val[lastIdx]? = some blkL ∧ edit.successor.term = blkL.term ∧
        f.blocks.val[edit.b.val]? = some blkB ∧ edit.successor.params = blkB.params ∧
        edit.successor.id = blkB.id := by
    rcases held.shape _ _ edit.beforeSucc with ⟨emptyB, _⟩ | found
    · exfalso
      have bSource : edit.b.val < f.blocks.val.length := held.length ▸ bInside
      obtain ⟨r', member⟩ := held.cover _ bSource
      have notSelf : r' ≠ edit.b.val := by
        rintro rfl; rw [emptyB] at member; cases member
      have rInside := (held.inside r' _ member).1
      obtain ⟨row', atRow'⟩ : ∃ row', before.val[r']? = some row' :=
        ⟨_, List.getElem?_eq_getElem (held.length ▸ rInside)⟩
      rcases held.shape _ _ atRow' with ⟨empty', _⟩ | ⟨rest', _, _, _, chain', _⟩
      · rw [empty'] at member; cases member
      rw [chain'] at member
      have inRest : edit.b.val ∈ rest' := by
        rcases List.mem_cons.mp member with same | inside
        · exact (notSelf same.symm).elim
        · exact inside
      have linked := held.links r'
      rw [chain'] at linked
      obtain ⟨l₁, p, l₂, split, ⟨blkP, target', args', atP, jumpP, named', _⟩⟩ :=
        predecessor_in_chain linked inRest
      have armP : edit.b.val ∈ blockTargets blkP := by
        refine List.mem_append_right _ ?_
        rw [jumpP, armTargets_jump, named']; exact List.mem_singleton_self _
      have pIsO : p = o := by
        by_contra different
        exact others p blkP atP different armP
      subst pIsO
      have pInR : p ∈ chains r' := by rw [chain', split]; simp
      have sameRow := held.unique p _ _ oInA pInR
      subst sameRow
      exact last_not_followed (held.distinct _) (chain'.trans split) (by rw [chainA]; exact lastA)
    · exact found
  exact ⟨restA, o, blkO, blkA, restB, lastIdx, blkL, blkB, chainA, lastA, atO, termA, atA, paramsA, idA,
    chainB, lastB, atL, termB, atB, paramsB, idB⟩

theorem Spliced.join {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count)
    {before after : alloc.vec.Vec ssa.SsaBlock} {a : Usize}
    {oldTable newTable : alloc.vec.Vec ssa.ValId} {chains : Nat → List Nat}
    (held : Spliced f plan.preds before chains)
    (edit : MergeBlocks.Join before after a oldTable newTable)
    (nonEntry : edit.b ≠ 0#usize) (oneIncoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    Spliced f plan.preds after (spliceChains chains a.val edit.b.val) := by
  have distinctRows : a.val ≠ edit.b.val := edit.distinct
  have aInside := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  have bInside := (List.getElem?_eq_some_iff.mp edit.beforeSucc).1
  have instrsA := held.instrs _ _ edit.beforePred
  have instrsB := held.instrs _ _ edit.beforeSucc
  obtain ⟨restA, o, blkO, blkA, restB, lastIdx, blkL, blkB, chainA, lastA, atO, termA, atA, paramsA, idA,
    chainB, lastB, atL, termB, atB, paramsB, idB⟩ := held.join_rows plan edit oneIncoming
  have jumpO : blkO.term = .Jump (UScalar.cast .U32 edit.b) edit.args := termA ▸ edit.jump
  -- Assemble the invariant.
  have aAfter := (List.getElem?_eq_some_iff.mp edit.afterPred).1
  have bAfter := (List.getElem?_eq_some_iff.mp edit.afterSucc).1
  have sameLength := rows_same_length aInside bInside aAfter bAfter edit.other
  have disjoint : ∀ c, c ∈ chains a.val → c ∈ chains edit.b.val → False :=
    fun c first second => distinctRows (held.unique c _ _ first second)
  refine ⟨sameLength.trans held.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r row atRow
    by_cases rowA : r = a.val
    · subst rowA
      cases Option.some.inj (atRow.symm.trans edit.afterPred)
      refine .inr ⟨restA ++ edit.b.val :: restB, lastIdx, blkL, blkA, ?_, ?_, atL, ?_, atA, ?_, ?_⟩
      · simp [spliceChains, chainA, chainB]
      · rw [show a.val :: (restA ++ edit.b.val :: restB) = (a.val :: restA) ++ (edit.b.val :: restB) by simp,
          List.getLast?_append_of_ne_nil _ (by simp)]
        exact lastB
      · rw [edit.terminator, termB]
      · rw [edit.params, paramsA]
      · rw [edit.id, idA]
    by_cases rowB : r = edit.b.val
    · subst rowB
      cases Option.some.inj (atRow.symm.trans edit.afterSucc)
      exact .inl ⟨by simp [spliceChains, rowA], rfl, rfl⟩
    · have unchanged := (edit.other r (Ne.symm rowA) (Ne.symm rowB)).symm.trans atRow
      simp only [spliceChains, rowA, rowB, ite_false]
      exact held.shape r row unchanged
  · intro r row atRow
    by_cases rowA : r = a.val
    · subst rowA
      cases Option.some.inj (atRow.symm.trans edit.afterPred)
      simp [spliceChains, List.flatMap_append, edit.instructions, instrsA, instrsB]
    by_cases rowB : r = edit.b.val
    · subst rowB
      cases Option.some.inj (atRow.symm.trans edit.afterSucc)
      simp [spliceChains, rowA]
    · have unchanged := (edit.other r (Ne.symm rowA) (Ne.symm rowB)).symm.trans atRow
      simp only [spliceChains, rowA, rowB, ite_false]
      exact held.instrs r row unchanged
  · intro r
    unfold spliceChains
    split
    · refine (held.links a.val).append (held.links edit.b.val) ?_
      intro x lastX y headY
      rw [chainA] at lastX
      rw [chainB] at headY
      cases Option.some.inj (lastX.symm.trans lastA)
      simp at headY
      subst headY
      exact ⟨blkO, _, edit.args, atO, jumpO, edit.indexVal, oneIncoming,
        fun zero => nonEntry (UScalar.eq_of_val_eq zero)⟩
    · split
      · exact .nil
      · exact held.links r
  · intro r
    unfold spliceChains
    split
    · exact List.nodup_append.mpr ⟨held.distinct _, held.distinct _,
        fun c first c' second same => disjoint c first (same ▸ second)⟩
    · split
      · exact List.nodup_nil
      · exact held.distinct r
  · intro r c member
    unfold spliceChains at member
    split at member
    · rename_i rowA
      subst rowA
      rcases List.mem_append.mp member with inA | inB
      · exact held.inside _ c inA
      · exact ⟨(held.inside a.val a.val (by rw [chainA]; exact List.mem_cons_self ..)).1,
          (held.inside _ c inB).2⟩
    · split at member
      · cases member
      · exact held.inside r c member
  · intro c inside
    obtain ⟨r, member⟩ := held.cover c inside
    by_cases rowA : r = a.val
    · subst rowA; exact ⟨a.val, by simp [spliceChains, member]⟩
    by_cases rowB : r = edit.b.val
    · subst rowB; exact ⟨a.val, by simp [spliceChains, member]⟩
    · exact ⟨r, by simp [spliceChains, rowA, rowB, member]⟩
  · intro c r r' first second
    have located : ∀ {t}, c ∈ spliceChains chains a.val edit.b.val t →
        (t = a.val ∧ (c ∈ chains a.val ∨ c ∈ chains edit.b.val)) ∨
          (t ≠ a.val ∧ t ≠ edit.b.val ∧ c ∈ chains t) := by
      intro t member
      unfold spliceChains at member
      split at member
      · exact .inl ⟨by assumption, List.mem_append.mp member⟩
      · split at member
        · cases member
        · exact .inr ⟨by assumption, by assumption, member⟩
    rcases located first with ⟨rfl, inOld⟩ | ⟨notA, notB, inR⟩ <;>
      rcases located second with ⟨rfl, inOld'⟩ | ⟨notA', notB', inR'⟩
    · rfl
    · rcases inOld with inA | inB
      · exact (notA' (held.unique c _ _ inR' inA)).elim
      · exact (notB' (held.unique c _ _ inR' inB)).elim
    · rcases inOld' with inA | inB
      · exact (notA (held.unique c _ _ inR inA)).elim
      · exact (notB (held.unique c _ _ inR inB)).elim
    · exact held.unique c _ _ inR inR'

/-- **Merge layout.** The rows of the production `merge_blocks` plan are
chains of source blocks: each live row is its own block followed by blocks
spliced in through single-entry `Jump`s, and every source block lies in
exactly one chain. -/
theorem MergeBlocks.Output.spliced {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) :
    ∃ chains, Spliced f plan.preds plan.rows chains := by
  suffices held : ∀ {rows : alloc.vec.Vec ssa.SsaBlock} {merged : U32} {table : alloc.vec.Vec ssa.ValId},
      MergeBlocks.History plan.preds (f.blocks, 0#u32, plan.initial) (rows, merged, table) →
      ∃ chains, Spliced f plan.preds rows chains from held plan.history
  intro rows merged table history
  generalize hStart : ((f.blocks, 0#u32, plan.initial) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = start at history
  generalize hFinish : ((rows, merged, table) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = finish at history
  induction history generalizing rows merged table with
  | refl =>
    subst hStart
    cases hFinish
    exact ⟨initialChains f, Spliced.initial f plan.preds⟩
  | @join before after _ _ oldTable newTable a past edit nonEntry oneIncoming _ ih =>
    cases hFinish
    obtain ⟨chains, spliced⟩ := ih rfl
    exact ⟨_, spliced.join plan edit nonEntry oneIncoming⟩

/-! ### The spliced rows fill the same PCs -/

/-- The PCs occupied by a list of blocks. -/
def width (blocks : List ssa.SsaBlock) : Nat :=
  (blocks.map (fun b => b.instrs.val.length + 1)).sum

theorem blockPc_end (f : ssa.SsaFunction) (base : Nat) :
    CoreToFullSsa.blockPc f base f.blocks.val.length = base + width f.blocks.val := by
  unfold CoreToFullSsa.blockPc width
  rw [List.take_length]
  generalize f.blocks.val = blocks
  induction blocks generalizing base with
  | nil => simp
  | cons b rest ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

private theorem sum_by_index {α : Type} (items : List α) (g : α → Nat) :
    (items.map g).sum =
      ((List.range items.length).map (fun r => ((items[r]?).map g).getD 0)).sum := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, ih,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Function.comp_def,
      List.getElem?_cons_succ]

private theorem sum_succ (l : List Nat) (h : Nat → Nat) :
    (l.map (fun r => h r + 1)).sum = (l.map h).sum + l.length := by
  induction l with
  | nil => simp
  | cons r rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem sum_flatMap (l : List Nat) (chains : Nat → List Nat) (g : Nat → Nat) :
    ((l.flatMap chains).map g).sum = (l.map (fun r => ((chains r).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons r rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

theorem Spliced.perm {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains) :
    ((List.range f.blocks.val.length).flatMap chains).Perm (List.range f.blocks.val.length) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
  · refine List.nodup_flatMap.mpr ⟨fun r _ => held.distinct r, ?_⟩
    exact (List.nodup_range).imp fun different c first second => different (held.unique c _ _ first second)
  · intro c
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨r, _, member⟩
      exact (held.inside r c member).2
    · intro inside
      obtain ⟨r, member⟩ := held.cover c inside
      exact ⟨r, (held.inside r c member).1, member⟩

/-- Splicing only regroups instructions, so the rows fill as many PCs as the
source blocks. -/
theorem Spliced.width_eq {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains) :
    width rows.val = width f.blocks.val := by
  let g := fun c => (sourceInstrs f c).length
  let n := f.blocks.val.length
  have rowsWidth : width rows.val = ((List.range n).map (fun r => ((chains r).map g).sum + 1)).sum := by
    unfold width
    rw [sum_by_index rows.val, held.length]
    congr 1
    apply List.map_congr_left
    intro r member
    have inside : r < rows.val.length := held.length ▸ List.mem_range.mp member
    have atRow := List.getElem?_eq_getElem inside
    simp only [atRow, Option.map_some, Option.getD_some, held.instrs r _ atRow, List.length_flatMap, g]
  have sourceWidth : width f.blocks.val = ((List.range n).map (fun c => g c + 1)).sum := by
    unfold width
    rw [sum_by_index f.blocks.val]
    congr 1
    apply List.map_congr_left
    intro c member
    have atC := List.getElem?_eq_getElem (List.mem_range.mp member)
    simp only [atC, Option.map_some, Option.getD_some, g, sourceInstrs]
  rw [rowsWidth, sourceWidth, sum_succ, sum_succ, ← sum_flatMap, (held.perm.map g).sum_eq]

/-- A plan without splices keeps the source function. -/
theorem MergeBlocks.Output.unchanged {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) (untouched : ¬ 0#u32 < count) : output = f := by
  rcases plan.finish with ⟨merged, _⟩ | ⟨_, finished⟩
  · exact (untouched merged).elim
  suffices rows : plan.rows = f.blocks by rw [finished, rows]
  have zero : count.val = 0 := by
    have : ¬ 0 < count.val := fun positive => untouched (by scalar_tac)
    omega
  suffices held : ∀ {rows : alloc.vec.Vec ssa.SsaBlock} {merged : U32} {table : alloc.vec.Vec ssa.ValId},
      MergeBlocks.History plan.preds (f.blocks, 0#u32, plan.initial) (rows, merged, table) →
      merged.val = 0 → rows = f.blocks from held plan.history zero
  intro rows merged table history
  generalize hStart : ((f.blocks, 0#u32, plan.initial) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = start at history
  generalize hFinish : ((rows, merged, table) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = finish at history
  induction history generalizing rows merged table with
  | refl =>
    subst hStart
    cases hFinish
    intro _; rfl
  | @join _ _ old _ _ _ _ _ _ _ _ increment _ =>
    cases hFinish
    intro none
    have := UScalar.add_equiv old 1#u32
    rw [increment] at this
    simp at this
    omega

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn

/-- **Resolved merge substitution.** When the production plan substitutes,
`apply_subst` rewrites each spliced row with the resolved table, and every
entry of that table is a GVN reference alias in the verified source. -/
theorem merge_resolved_aliases {World : Type} {program : Program} {f output : ssa.SsaFunction}
    {count : U32} {base : Nat} (code : ReferenceFunctionCode program f base)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (run : opt.rewrite.merge_blocks f = ok (count, output))
    (plan : MergeBlocks.Output f output count) (runtime : Runtime World)
    {resolved : Slice ssa.ValId}
    (applied : opt.rewrite.apply_subst { f with blocks := plan.rows } plan.table.slice =
      ok (output, resolved)) :
    ScopedAliases code runtime resolved ∧ RewrittenBlocks resolved plan.rows output.blocks := by
  obtain ⟨resolving, rewritten⟩ := production_apply_substitution applied
  have table := merge_scoped_aliases code accepted fits edgesFit run plan runtime
  have same : plan.table.deref = plan.table.slice := by
    rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val]; rfl
  exact ⟨ScopedAliases.resolve (same ▸ table) resolving, rewritten⟩

private theorem RewrittenBlocks.width_eq {aliases : Slice ssa.ValId}
    {source target : alloc.vec.Vec ssa.SsaBlock} (rewritten : RewrittenBlocks aliases source target) :
    width target.val = width source.val := by
  unfold width
  rw [sum_by_index target.val, sum_by_index source.val, rewritten.1]
  congr 1
  apply List.map_congr_left
  intro r member
  have atRow := List.getElem?_eq_getElem (List.mem_range.mp member)
  obtain ⟨out, outAt, same⟩ := rewritten.2 r _ atRow
  simp only [atRow, outAt, Option.map_some, Option.getD_some, same.code.1]

/-- **Merge keeps the code size.** The production output has as many blocks
as its input and its code fills the same number of PCs, so every function
placed after it keeps its PCs. -/
theorem merge_blocks_width {f output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) :
    output.blocks.val.length = f.blocks.val.length ∧ width output.blocks.val = width f.blocks.val := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  obtain ⟨chains, held⟩ := MergeBlocks.Output.spliced plan
  rcases plan.finish with ⟨_, resolved, applied⟩ | ⟨_, finished⟩
  · obtain ⟨_, rewritten⟩ := production_apply_substitution applied
    exact ⟨rewritten.1.trans held.length, (RewrittenBlocks.width_eq rewritten).trans held.width_eq⟩
  · rw [finished]
    exact ⟨held.length, held.width_eq⟩

/-- A production run that splices nothing returns its input. -/
theorem merge_blocks_unchanged {f output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks f = ok (count, output)) (untouched : ¬ 0#u32 < count) :
    output = f := by
  obtain ⟨plan⟩ := MergeBlocks.production_output run
  exact MergeBlocks.Output.unchanged plan untouched

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
