import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksLayout
import BeamcProofs.Opt.Extracted.RewriteSubst
import BeamcProofs.Opt.Extracted.VerifyValueBounds
/-
  The entries of the production `merge_blocks` substitution table.

  Every entry of the final table that moves a value records a splice: the
  value is a parameter of an absorbed row (a row with an empty chain), and
  its replacement is the argument that the single `Jump` into that row
  passes for it. Conversely, every parameter of an absorbed row is bound
  this way. Rows are tracked with the same chains as `Spliced`.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok add1_ok push_ok)
open RewriteSubst (bindParameters)
open FullPassSound.Gvn (verifierBlockDefinitions)

/-- `v` is a parameter of the absorbed row `b`, and `w` is what the single
`Jump` into `b` passes for it. -/
def AbsorbedBinding (f : ssa.SsaFunction) (chains : Nat → List Nat) (v w : ssa.ValId) : Prop :=
  ∃ (b o k : Nat) (blkO blkB : ssa.SsaBlock) (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId),
    chains b = [] ∧ b < f.blocks.val.length ∧ o ≠ b ∧ f.blocks.val[o]? = some blkO ∧
    blkO.term = .Jump target args ∧ target.val = b ∧ f.blocks.val[b]? = some blkB ∧
    blkB.params.val[k]? = some v ∧ args.val[k]? = some w

/-- The shape of a scan table against the scan chains. -/
structure TableBindings (f : ssa.SsaFunction) (chains : Nat → List Nat)
    (table : alloc.vec.Vec ssa.ValId) : Prop where
  length : table.val.length = f.val_types.val.length
  moved : ∀ (v w : ssa.ValId), table.val[v.val]? = some w → w ≠ v → AbsorbedBinding f chains v w
  bound : ∀ (b k : Nat) (blkB : ssa.SsaBlock) (p : ssa.ValId), chains b = [] → b < f.blocks.val.length →
    f.blocks.val[b]? = some blkB → blkB.params.val[k]? = some p →
    ∃ w, table.val[p.val]? = some w ∧ AbsorbedBinding f chains p w

/-! ### Parameter binding -/

private theorem bind_length (table : List ssa.ValId) (pairs : List (ssa.ValId × ssa.ValId)) :
    (bindParameters table pairs).length = table.length := by
  induction pairs generalizing table with
  | nil => rfl
  | cons pair rest ih =>
    simp only [bindParameters, List.foldl_cons] at ih ⊢
    rw [ih, List.length_set]

private theorem bind_other (table : List ssa.ValId) (pairs : List (ssa.ValId × ssa.ValId)) (i : Nat)
    (absent : ∀ pair ∈ pairs, pair.1.val ≠ i) :
    (bindParameters table pairs)[i]? = table[i]? := by
  induction pairs generalizing table with
  | nil => rfl
  | cons pair rest ih =>
    simp only [bindParameters, List.foldl_cons] at ih ⊢
    rw [ih _ (fun other member => absent other (List.mem_cons_of_mem _ member)),
      List.getElem?_set_ne (absent pair (List.mem_cons_self ..))]

private theorem bind_hit (table : List ssa.ValId) (pairs : List (ssa.ValId × ssa.ValId)) (i : Nat)
    (inside : i < table.length) (present : ∃ pair ∈ pairs, pair.1.val = i) :
    ∃ pair ∈ pairs, pair.1.val = i ∧ (bindParameters table pairs)[i]? = some pair.2 := by
  induction pairs generalizing table with
  | nil => obtain ⟨_, member, _⟩ := present; cases member
  | cons pair rest ih =>
    simp only [bindParameters, List.foldl_cons] at ih ⊢
    by_cases later : ∃ other ∈ rest, other.1.val = i
    · obtain ⟨other, member, named, found⟩ := ih (table.set pair.1.val pair.2) (by rw [List.length_set]; exact inside) later
      exact ⟨other, List.mem_cons_of_mem _ member, named, found⟩
    · obtain ⟨first, member, named⟩ := present
      have head : first = pair := by
        rcases List.mem_cons.mp member with same | inRest
        · exact same
        · exact (later ⟨first, inRest, named⟩).elim
      subst head
      refine ⟨first, List.mem_cons_self .., named, ?_⟩
      have rest := bind_other (table.set first.1.val first.2) rest i
        (fun other member same => later ⟨other, member, same⟩)
      simp only [bindParameters] at rest
      rw [rest, named, List.getElem?_set_self inside]

theorem zip_member {params args : List ssa.ValId} {pair : ssa.ValId × ssa.ValId}
    (member : pair ∈ params.zip args) : ∃ k : Nat, params[k]? = some pair.1 ∧ args[k]? = some pair.2 := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some] at at_
  exact ⟨k, at_.1, at_.2⟩

/-! ### The scan keeps the bindings -/

private theorem identity_length {count : Usize} {aliases : alloc.vec.Vec ssa.ValId}
    (created : opt.rewrite.identity_subst count = ok aliases) :
    aliases.val.length = count.val := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at created
  refine Extracted.loop_partial _
    (fun (values, index) => values.val.length = index.val ∧ index.val ≤ count.val)
    (fun values => values.val.length = count.val)
    ?_ _ ⟨rfl, Nat.zero_le _⟩ _ created
  rintro ⟨values, index⟩ ⟨length, inside⟩
  constructor
  · intro result finished
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at finished
    split at finished
    · simp [bind_eq_ok] at finished
    · rename_i past
      cases ControlFlow.done.inj (Result.ok_injective finished)
      change ¬ index.val < count.val at past
      omega
  · rintro ⟨next, later⟩ step
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
    split at step
    · rename_i continues
      simp only [bind_eq_ok] at step
      obtain ⟨pushed, appended, advanced, counted, step⟩ := step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      change pushed.val.length = advanced.val ∧ advanced.val ≤ count.val
      rw [push_ok _ _ _ appended, List.length_append, List.length_singleton, length, add1_ok _ _ counted]
      exact ⟨rfl, Nat.succ_le_of_lt continues⟩
    · simp at step

theorem TableBindings.initial {f : ssa.SsaFunction} {initial : alloc.vec.Vec ssa.ValId}
    (identity : opt.rewrite.identity_subst f.val_types.len = ok initial) :
    TableBindings f (initialChains f) initial := by
  refine ⟨by rw [identity_length identity]; rfl, ?_, ?_⟩
  · intro v w found moved
    exact (moved (FullPassSound.Gvn.production_initial_alias_lookup identity found)).elim
  · intro b _ _ _ empty inside
    simp [initialChains, inside] at empty

/-- Parameters of distinct rows of a verified function are distinct. -/
theorem params_owner {f : ssa.SsaFunction} (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {x y : Nat} {blkX blkY : ssa.SsaBlock} {p : ssa.ValId}
    (atX : f.blocks.val[x]? = some blkX) (atY : f.blocks.val[y]? = some blkY)
    (inX : p ∈ blkX.params.val) (inY : p ∈ blkY.params.val) : x = y := by
  obtain ⟨xInside, xIs⟩ := List.getElem?_eq_some_iff.mp atX
  obtain ⟨yInside, yIs⟩ := List.getElem?_eq_some_iff.mp atY
  have disjoint := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp unique).2
  have memX : p ∈ verifierBlockDefinitions f.blocks.val[x] := by
    rw [xIs]; exact List.mem_append_left _ inX
  have memY : p ∈ verifierBlockDefinitions f.blocks.val[y] := by
    rw [yIs]; exact List.mem_append_left _ inY
  rcases Nat.lt_trichotomy x y with smaller | same | larger
  · exact (disjoint x y xInside yInside smaller memX memY).elim
  · exact same
  · exact (disjoint y x yInside xInside larger memY memX).elim

theorem TableBindings.join {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) (struct : BeamcProofs.Ssa.StructOK f)
    (paramBounds : ∀ blk ∈ f.blocks.val, ∀ v ∈ blk.params.val, v.val < f.val_types.val.length)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {before after : alloc.vec.Vec ssa.SsaBlock} {a : Usize} {oldTable newTable : alloc.vec.Vec ssa.ValId}
    {chains : Nat → List Nat} (held : Spliced f plan.preds before chains)
    (table : TableBindings f chains oldTable) (edit : MergeBlocks.Join before after a oldTable newTable)
    (oneIncoming : plan.preds.val[edit.b.val]? = some 1#u32) :
    TableBindings f (spliceChains chains a.val edit.b.val) newTable := by
  obtain ⟨restA, o, blkO, _, restB, _, _, blkB, chainA, lastA, atO, termA, _, _, _,
    chainB, _, _, _, atB, paramsB, _⟩ := held.join_rows plan edit oneIncoming
  have oNotB : o ≠ edit.b.val := by
    intro same
    have inA : o ∈ chains a.val := chainA ▸ List.mem_of_getLast? lastA
    have inB : o ∈ chains edit.b.val := by rw [chainB, same]; exact List.mem_cons_self ..
    exact edit.distinct (held.unique o _ _ inA inB)
  have jumpO : blkO.term = .Jump (UScalar.cast .U32 edit.b) edit.args := termA ▸ edit.jump
  have bInside : edit.b.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp atB).1
  have arity : edit.successor.params.val.length = edit.args.val.length := by
    obtain ⟨_, blocksOk⟩ := struct
    have oInside := (List.getElem?_eq_some_iff.mp atO).1
    have termOk := (blocksOk o oInside).1
    rw [(List.getElem?_eq_some_iff.mp atO).2, jumpO] at termOk
    obtain ⟨dstInside, lengths, _⟩ := termOk
    have dst : f.blocks.val[(UScalar.cast .U32 edit.b).val]'dstInside = blkB := by
      have h := atB
      rw [← edit.indexVal] at h
      exact Option.some.inj ((List.getElem?_eq_getElem dstInside).symm.trans h)
    rw [paramsB, ← dst]
    exact lengths
  have rebound := RewriteSubst.merge_parameter_table arity edit.binding
  let pairs := edit.successor.params.val.zip edit.args.val
  have emptyB : spliceChains chains a.val edit.b.val edit.b.val = [] := by
    simp [spliceChains, Ne.symm edit.distinct]
  have keepEmpty : ∀ c, chains c = [] → spliceChains chains a.val edit.b.val c = [] := by
    intro c empty
    unfold spliceChains
    split
    · rename_i atA
      subst atA
      rw [chainA] at empty
      cases empty
    · split
      · rfl
      · exact empty
  have keepBinding : ∀ v w, AbsorbedBinding f chains v w →
      AbsorbedBinding f (spliceChains chains a.val edit.b.val) v w := by
    rintro v w ⟨c, o', k, blkO', blkC, target, args, empty, rest⟩
    exact ⟨c, o', k, blkO', blkC, target, args, keepEmpty c empty, rest⟩
  have newBinding : ∀ (k : Nat) (p w : ssa.ValId), edit.successor.params.val[k]? = some p →
      edit.args.val[k]? = some w → AbsorbedBinding f (spliceChains chains a.val edit.b.val) p w := by
    intro k p w param arg
    rw [paramsB] at param
    exact ⟨edit.b.val, o, k, blkO, blkB, _, edit.args, emptyB, bInside, oNotB, atO, jumpO, edit.indexVal,
      atB, param, arg⟩
  have keys : ∀ pair ∈ pairs, pair.1 ∈ blkB.params.val := by
    intro pair member
    obtain ⟨k, atK, _⟩ := zip_member member
    rw [← paramsB]
    exact List.mem_of_getElem? atK
  refine ⟨?_, ?_, ?_⟩
  · rw [rebound, bind_length]; exact table.length
  · intro v w found moved
    rw [rebound] at found
    by_cases hit : ∃ pair ∈ pairs, pair.1.val = v.val
    · have inside : v.val < oldTable.val.length := by
        have := (List.getElem?_eq_some_iff.mp found).1
        rwa [bind_length] at this
      obtain ⟨pair, member, named, value⟩ := bind_hit oldTable.val pairs v.val inside hit
      obtain ⟨k, atK, argK⟩ := zip_member member
      have samePair : pair.1 = v := UScalar.eq_of_val_eq named
      have sameValue : pair.2 = w := Option.some.inj (value.symm.trans found)
      rw [samePair] at atK
      rw [sameValue] at argK
      exact newBinding k v w atK argK
    · rw [bind_other _ _ _ (fun pair member same => hit ⟨pair, member, same⟩)] at found
      exact keepBinding _ _ (table.moved v w found moved)
  · intro c k blk p empty inside atC param
    by_cases same : c = edit.b.val
    · subst same
      cases Option.some.inj (atC.symm.trans atB)
      have pInside : p.val < oldTable.val.length := by
        rw [table.length]
        exact paramBounds _ (List.mem_of_getElem? atB) p (List.mem_of_getElem? param)
      have kArgs : k < edit.args.val.length := by
        rw [← arity, paramsB]; exact (List.getElem?_eq_some_iff.mp param).1
      have pairIn : (p, edit.args.val[k]) ∈ pairs := by
        apply List.mem_iff_getElem?.mpr
        refine ⟨k, ?_⟩
        rw [List.getElem?_zip_eq_some]
        exact ⟨by rw [paramsB]; exact param, List.getElem?_eq_getElem kArgs⟩
      obtain ⟨pair, member, named, value⟩ := bind_hit oldTable.val pairs p.val pInside ⟨_, pairIn, rfl⟩
      obtain ⟨k', atK, argK⟩ := zip_member member
      have samePair : pair.1 = p := UScalar.eq_of_val_eq named
      rw [samePair] at atK
      exact ⟨pair.2, by rw [rebound]; exact value, newBinding k' p pair.2 atK argK⟩
    · have wasEmpty : chains c = [] := by
        unfold spliceChains at empty
        split at empty
        · rename_i atA
          subst atA
          rw [chainA] at empty
          cases empty
        · simpa [same] using empty
      obtain ⟨w, found, binding⟩ := table.bound c k blk p wasEmpty inside atC param
      refine ⟨w, ?_, keepBinding _ _ binding⟩
      rw [rebound, bind_other _ _ _ ?_]
      · exact found
      · intro pair member named
        have inB := keys pair member
        rw [UScalar.eq_of_val_eq named] at inB
        exact same (params_owner unique atC atB (List.mem_of_getElem? param) inB)

/-- **Merge table bindings.** The final production table moves exactly the
parameters of absorbed rows, each to an argument of the single `Jump` into
its row. The chains are those of `Spliced`. -/
theorem MergeBlocks.Output.spliced_bindings_of {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) (struct : BeamcProofs.Ssa.StructOK f)
    (paramBounds : ∀ blk ∈ f.blocks.val, ∀ v ∈ blk.params.val, v.val < f.val_types.val.length)
    (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) :
    ∃ chains, Spliced f plan.preds plan.rows chains ∧ TableBindings f chains plan.table := by
  suffices held : ∀ {rows : alloc.vec.Vec ssa.SsaBlock} {merged : U32} {table : alloc.vec.Vec ssa.ValId},
      MergeBlocks.History plan.preds (f.blocks, 0#u32, plan.initial) (rows, merged, table) →
      ∃ chains, Spliced f plan.preds rows chains ∧ TableBindings f chains table from held plan.history
  intro rows merged table history
  generalize hStart : ((f.blocks, 0#u32, plan.initial) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = start at history
  generalize hFinish : ((rows, merged, table) :
    alloc.vec.Vec ssa.SsaBlock × U32 × alloc.vec.Vec ssa.ValId) = finish at history
  induction history generalizing rows merged table with
  | refl =>
    subst hStart
    cases hFinish
    exact ⟨initialChains f, Spliced.initial f plan.preds, TableBindings.initial plan.identity⟩
  | @join before after _ _ oldTable newTable a past edit nonEntry oneIncoming _ ih =>
    cases hFinish
    obtain ⟨chains, spliced, bindings⟩ := ih rfl
    exact ⟨_, spliced.join plan edit nonEntry oneIncoming,
      bindings.join plan struct paramBounds unique spliced edit oneIncoming⟩


/-- `spliced_bindings_of` for a function accepted by the verifier. -/
theorem MergeBlocks.Output.spliced_bindings {f output : ssa.SsaFunction} {count : U32}
    (plan : MergeBlocks.Output f output count) (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f)
    (fits : FullPassSound.Gvn.instructionCount f.blocks.val < 2 ^ 32) :
    ∃ chains, Spliced f plan.preds plan.rows chains ∧ TableBindings f chains plan.table :=
  MergeBlocks.Output.spliced_bindings_of plan accepted.struct
    (fun blk hblk => (BeamcProofs.Opt.Preserve.value_bounds_of_facts accepted blk hblk).1)
    (FullPassSound.Gvn.verified_unique_destinations accepted fits)

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
