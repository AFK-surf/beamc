import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksTable
import BeamcProofs.Opt.Extracted.MergeBlocksAlias
/-
  Substitution chains of `merge_blocks` descend in the reference CFG.

  The rank of an absorbed parameter is the length of a shortest CFG path to
  its row's entry. The argument bound to it is read by the `Jump` into that
  row, which is the row's only incoming edge, so the argument's definition
  lies strictly earlier on every shortest path. Hence every step of a table
  chain from a value that is in scope at a reachable point either stops at a
  kept value or strictly lowers the rank.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open MergeBlocksPreds

/-! ### Walks with a length -/

section Walks

variable {Node : Type} (edge : Node → Node → Prop)

/-- A walk of a given length. -/
inductive Walk (start : Node) : Node → Nat → Prop where
  | refl : Walk start start 0
  | tail {b c : Node} {n : Nat} : Walk start b n → edge b c → Walk start c (n + 1)

variable {edge}

theorem Walk.of_reach {a b : Node} (reach : Relation.ReflTransGen edge a b) : ∃ n, Walk edge a b n := by
  induction reach with
  | refl => exact ⟨0, .refl⟩
  | tail _ step ih => obtain ⟨n, walk⟩ := ih; exact ⟨n + 1, walk.tail step⟩

theorem Walk.reach {a b : Node} {n : Nat} (walk : Walk edge a b n) : Relation.ReflTransGen edge a b := by
  induction walk with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

theorem Walk.zero {a b : Node} (walk : Walk edge a b 0) : a = b := by
  cases walk
  rfl

theorem Walk.last {a b : Node} {n : Nat} (walk : Walk edge a b n) (moved : a ≠ b) :
    ∃ m y, n = m + 1 ∧ Walk edge a y m ∧ edge y b := by
  cases walk with
  | refl => exact (moved rfl).elim
  | tail prior step => exact ⟨_, _, rfl, prior, step⟩

/-- A walk either avoids `excluded` after its start or reaches it no later
than its end, strictly earlier unless it ends there. -/
theorem Walk.avoid_or_visit {start finish excluded : Node} {n : Nat}
    (walk : Walk edge start finish n) :
    PathAvoids edge excluded start finish ∨
      ∃ m, Walk edge start excluded m ∧ m ≤ n ∧ (m < n ∨ finish = excluded) := by
  induction walk with
  | refl =>
    by_cases here : start = excluded
    · exact .inr ⟨0, here ▸ .refl, le_refl _, .inr here⟩
    · exact .inl .refl
  | @tail b c n prior step ih =>
    rcases ih with avoids | ⟨m, visit, before, _⟩
    · by_cases here : c = excluded
      · exact .inr ⟨n + 1, here ▸ prior.tail step, le_refl _, .inr here⟩
      · exact .inl (avoids.tail ⟨step, here⟩)
    · exact .inr ⟨m, visit, by omega, .inl (by omega)⟩

open Classical in
/-- The length of a shortest walk. -/
noncomputable def dist (edge : Node → Node → Prop) (start target : Node) : Nat :=
  if h : ∃ n, Walk edge start target n then Nat.find h else 0

theorem dist_le {start target : Node} {n : Nat} (walk : Walk edge start target n) :
    dist edge start target ≤ n := by
  classical
  have h : ∃ n, Walk edge start target n := ⟨n, walk⟩
  unfold dist
  rw [dite_eq_left]
  exact Nat.find_min' h walk

theorem dist_walk {start target : Node} (reach : ∃ n, Walk edge start target n) :
    Walk edge start target (dist edge start target) := by
  classical
  unfold dist
  rw [dite_eq_left]
  exact Nat.find_spec reach

/-- A node that every path to a reachable node passes lies strictly closer
to the start. -/
theorem dist_lt_of_dominates {start definition use : Node}
    (reach : Relation.ReflTransGen edge start use) (different : definition ≠ use)
    (dominates : DominatesFrom edge start definition use) :
    dist edge start definition < dist edge start use := by
  have shortest := dist_walk (Walk.of_reach reach)
  rcases dominates with root | blocked
  · subst root
    have zero : dist edge definition definition = 0 := Nat.le_zero.mp (dist_le .refl)
    rw [zero]
    by_contra none
    have flat : dist edge definition use = 0 := by omega
    rw [flat] at shortest
    exact different shortest.zero
  · rcases shortest.avoid_or_visit (excluded := definition) with avoids | ⟨m, visit, _, earlier⟩
    · exact (blocked avoids).elim
    · rcases earlier with smaller | atEnd
      · exact Nat.lt_of_le_of_lt (dist_le visit) smaller
      · exact (different atEnd.symm).elim

/-- A dominator of a reachable node is reachable. -/
theorem reach_of_dominates {start definition use : Node}
    (reach : Relation.ReflTransGen edge start use) (dominates : DominatesFrom edge start definition use) :
    Relation.ReflTransGen edge start definition := by
  obtain ⟨n, walk⟩ := Walk.of_reach reach
  rcases dominates with root | blocked
  · rw [root]
  · rcases walk.avoid_or_visit (excluded := definition) with avoids | ⟨m, visit, _, _⟩
    · exact (blocked avoids).elim
    · exact visit.reach

end Walks

/-! ### Absorbed rows have one recorded incoming edge -/

theorem Spliced.absorbed_one {f : ssa.SsaFunction} {preds : alloc.vec.Vec U32}
    {rows : alloc.vec.Vec ssa.SsaBlock} {chains : Nat → List Nat} (held : Spliced f preds rows chains)
    {c : Nat} (inside : c < f.blocks.val.length) (empty : chains c = []) :
    c ≠ 0 ∧ ∃ hb : c < preds.val.length, (preds.val[c]'hb).val = 1 := by
  obtain ⟨r, member⟩ := held.cover c inside
  have rInside := (held.inside r c member).1
  obtain ⟨row, atRow⟩ : ∃ row, rows.val[r]? = some row :=
    ⟨_, List.getElem?_eq_getElem (held.length ▸ rInside)⟩
  rcases held.shape r row atRow with ⟨emptyR, _⟩ | ⟨rest, _, _, _, chain, _⟩
  · rw [emptyR] at member; cases member
  have notHead : c ≠ r := by rintro rfl; rw [empty] at member; cases member
  have inRest : c ∈ rest := by
    rw [chain] at member
    rcases List.mem_cons.mp member with same | found
    · exact (notHead same).elim
    · exact found
  have linked := held.links r
  rw [chain] at linked
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, one, nonEntry⟩⟩ := predecessor_in_chain linked inRest
  obtain ⟨hb, value⟩ := List.getElem?_eq_some_iff.mp one
  exact ⟨nonEntry, hb, by rw [value]; rfl⟩

/-! ### The rank decreases along a binding -/

/-- **Rank step.** Let `p` be a parameter of an absorbed row `b` whose entry
is reachable, bound to `w` by the `Jump` from `o`. If `w` is a parameter of
a row `b'`, the entry of `b'` is strictly closer to the function entry. -/
theorem binding_rank_lt {program : Program} {f output : ssa.SsaFunction} {count : U32} {base : Nat}
    (code : ReferenceFunctionCode program f base) (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (plan : MergeBlocks.Output f output count) {chains : Nat → List Nat}
    (held : Spliced f plan.preds plan.rows chains)
    {b o k : Nat} {blkO blkB : ssa.SsaBlock} {target : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {w : ssa.ValId} (empty : chains b = []) (bInside : b < f.blocks.val.length)
    (atO : f.blocks.val[o]? = some blkO) (jump : blkO.term = .Jump target args) (named : target.val = b)
    (atB : f.blocks.val[b]? = some blkB) (arg : args.val[k]? = some w)
    (reach : Relation.ReflTransGen (CfgSuccessor code.cfg) base (blockPc f base b))
    {b' k' : Nat} {blkB' : ssa.SsaBlock} (atB' : f.blocks.val[b']? = some blkB')
    (param' : blkB'.params.val[k']? = some w) :
    dist (CfgSuccessor code.cfg) base (blockPc f base b') < dist (CfgSuccessor code.cfg) base (blockPc f base b) := by
  obtain ⟨nonEntry, hb, one⟩ := held.absorbed_one bInside empty
  have entryAfterBase : blockPc f base b ≠ base := by
    have := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.pos_of_ne_zero nonEntry) (by omega)
    omega
  -- The last step of a shortest walk to `b`'s entry leaves `o`'s terminator.
  have shortest := dist_walk (Walk.of_reach reach)
  obtain ⟨d, previous, lengthIs, prior, step⟩ := shortest.last (Ne.symm entryAfterBase)
  obtain ⟨writes, edge⟩ := step
  have inside := walk_inside code.closed prior.reach
  have atTerm := MergeBlocks.Output.entry_edge_source code plan hb one atO jump named inside edge
  subst atTerm
  have termDist := dist_le prior
  -- `w` is read by `o`'s terminator.
  have atTarget : f.blocks.val[target.val]? = some blkB := named ▸ atB
  obtain ⟨dEdge, _, lowered, arguments, lengths⟩ := jump_code code atO jump atTarget
  let entry := code.entry.params.val
  have kParams : k < blkB.params.val.length := by
    rw [lengths]; exact (List.getElem?_eq_some_iff.mp arg).1
  obtain ⟨p, param⟩ : ∃ p, blkB.params.val[k]? = some p := ⟨_, List.getElem?_eq_getElem kParams⟩
  have argMember : operand entry w ∈ controlOperands (.condBr (.constant (.bool true)) dEdge dEdge) := by
    have pair : (slot entry p, operand entry w) ∈ dEdge.arguments := by
      rw [arguments]
      apply List.mem_map.mpr
      refine ⟨(p, w), ?_, rfl⟩
      exact List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_zip_eq_some]; exact ⟨param, arg⟩⟩
    simp only [controlOperands, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inl ⟨_, pair, rfl⟩)
  obtain ⟨writer, wSite, wDom⟩ := code.terminator_reads_scope accepted fits edgesFit atO lowered argMember
  have site' : ReferenceWriteSite f base w (blockPc f base b') :=
    ⟨b', 0, blkB', blkB'.params.val, atB', rfl, List.mem_of_getElem? param', rfl⟩
  have sameWriter := wSite.unique (verified_unique_destinations accepted fits) site'
  subst sameWriter
  by_cases different : blockPc f base b' = blockPc f base o + blkO.instrs.val.length
  · rw [different]
    omega
  · have closer := dist_lt_of_dominates prior.reach different wDom
    omega

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
