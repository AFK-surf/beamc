import BeamcCore.LowerRt.Funs
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Sim.SsaToMach.LowerRtLiteralPlan

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.LowerRt
open BeamcCore.LowerRt.lower_rt.literal_placement (UseSite)
open BeamcProofs.Opt.Extracted (loop_partial)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok sidx_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcCore.LowerRt.LiteralPlacementModel (Move)

/-- Recording a use keeps the first position in a block and permanently
rejects values used in a second block. -/
def markUse (block first : Usize) : UseSite → UseSite
  | .None => .OneBlock block first
  | .OneBlock earlier index => if earlier = block then .OneBlock earlier index else .MultipleBlocks
  | .MultipleBlocks => .MultipleBlocks

private theorem markUse_twice (block first : Usize) (site : UseSite) :
    markUse block first (markUse block first site) = markUse block first site := by
  cases site with
  | None => simp [markUse]
  | OneBlock earlier index =>
    by_cases same : earlier = block <;> simp [markUse, same]
  | MultipleBlocks => rfl

private theorem slice_index_mut {T : Type} {items : Slice T} {index : Usize}
    {value : T} {write : T → Slice T}
    (run : Slice.index_mut_usize items index = ok (value, write)) :
    ∃ inside : index.val < items.val.length, value = items.val[index.val] ∧
      write = items.set index := by
  unfold Slice.index_mut_usize at run
  obtain ⟨old, atOld, returned⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, found⟩ := sidx_ok _ _ _ atOld
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  exact ⟨inside, found, rfl⟩

/-- Each successful scan changes exactly the entries named by its inputs.
Multiple occurrences of a value in the same instruction are idempotent. -/
theorem record_uses_lookup {initial uses output} {block first : Usize}
    (run : lower_rt.literal_placement.record_uses initial uses block first = ok output) :
    ∀ j, output.val[j]? =
      initial.val[j]?.map (fun site =>
        if j ∈ uses.val.map (·.val) then markUse block first site else site) := by
  let covered := fun (current : Slice UseSite) (n : Nat) =>
    ∀ j, current.val[j]? =
      initial.val[j]?.map (fun site =>
        if j ∈ (uses.val.take n).map (·.val) then markUse block first site else site)
  simp only [lower_rt.literal_placement.record_uses,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok] at run
  unfold lower_rt.literal_placement.record_uses_loop at run
  suffices complete : covered output uses.val.length by
    intro j
    simpa only [covered, List.take_length] using complete j
  refine loop_partial _
    (fun (iter, current) => iter.slice = uses ∧ iter.i ≤ uses.val.length ∧ covered current iter.i)
    (fun current => covered current uses.val.length)
    ?_ _ ⟨rfl, Nat.zero_le _, by simp [covered]⟩ _ run
  · rintro ⟨⟨input, k⟩, current⟩ ⟨sameSlice, bounded, invariant⟩
    change input = uses at sameSlice
    subst input
    change k ≤ uses.val.length at bounded
    change covered current k at invariant
    constructor
    · intro result stopped
      simp only [lower_rt.literal_placement.record_uses_loop.body,
        core.slice.iter.IteratorSliceIter.next] at stopped
      split at stopped
      · simp only [bind_ok] at stopped
        obtain ⟨_, _, rest⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨⟨site, write⟩, _, rest⟩ := (bind_eq_ok _ _ _).mp rest
        cases site <;> simp_all [bind_ok]
      · rename_i endAt
        simp only [bind_ok] at stopped
        cases Result.ok_injective stopped
        change ¬ k < uses.val.length at endAt
        have finished : k = uses.val.length := by omega
        simpa only [finished] using invariant
    · rintro ⟨nextIter, next⟩ advanced
      simp only [lower_rt.literal_placement.record_uses_loop.body,
        core.slice.iter.IteratorSliceIter.next] at advanced
      split at advanced
      · rename_i inside
        have inList : k < uses.val.length := inside
        let value : ssa.ValId := uses[k]'inside
        have valueAt : uses.val[k]'inList = value := rfl
        let position := UScalar.cast .Usize value
        have positionVal : position.val = value.val := cast_usize _
        simp only [bind_ok, lift] at advanced
        obtain ⟨⟨site, write⟩, opened, rest⟩ := (bind_eq_ok _ _ _).mp advanced
        change Slice.index_mut_usize current position = ok (site, write) at opened
        obtain ⟨valid, atSite, rfl⟩ := slice_index_mut opened
        have step : nextIter = ⟨uses, k + 1⟩ ∧ next = current.set position (markUse block first site) := by
          cases site with
          | None =>
            exact ⟨(Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective rest))).1.symm,
              (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective rest))).2.symm⟩
          | OneBlock earlier index =>
            change (if (earlier != block) = true then
                ok (cont (⟨uses, k + 1⟩, current.set position .MultipleBlocks))
              else
                ok (cont (⟨uses, k + 1⟩, current.set position (.OneBlock earlier index)))) =
              ok (cont (nextIter, next)) at rest
            by_cases different : (earlier != block) = true
            · rw [ite_eq_left different] at rest
              have differentBlock : earlier ≠ block := bne_iff_ne.mp different
              simp only [markUse, ite_eq_right differentBlock]
              obtain ⟨a, b⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective rest))
              exact ⟨a.symm, b.symm⟩
            · rw [ite_eq_right different] at rest
              have sameBlock : earlier = block := by
                by_contra differentBlock
                exact different (bne_iff_ne.mpr differentBlock)
              simp only [markUse, ite_eq_left sameBlock]
              obtain ⟨a, b⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective rest))
              exact ⟨a.symm, b.symm⟩
          | MultipleBlocks =>
            exact ⟨(Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective rest))).1.symm,
              (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective rest))).2.symm⟩
        obtain ⟨rfl, rfl⟩ := step
        refine ⟨rfl, Nat.succ_le_of_lt inList, ?_⟩
        change covered (current.set position (markUse block first site)) (k + 1)
        intro j
        have atOld : current.val[position.val]? = some site :=
          (List.getElem?_eq_getElem valid).trans (congrArg some atSite.symm)
        rw [Slice.set_val_eq, List.take_succ_eq_append_getElem inList, List.map_append, List.map_singleton, valueAt]
        by_cases same : j = value.val
        · have indexEq : position.val = j := positionVal.trans same.symm
          rw [indexEq] at valid atOld ⊢
          rw [List.getElem?_set_self valid]
          have before := invariant j
          rw [atOld] at before
          have now : j ∈ List.map UScalar.val (uses.val.take k) ++ [value.val] :=
            List.mem_append.mpr (.inr (List.mem_singleton.mpr same))
          simp only [ite_eq_left now]
          have marked := congrArg (Option.map (markUse block first)) before
          simp only [Option.map_some, Option.map_map] at marked
          convert marked using 2
          funext prior
          change markUse block first prior = markUse block first (if _ then _ else _)
          split
          · exact (markUse_twice block first prior).symm
          · rfl
        · rw [List.getElem?_set_ne (by simpa only [positionVal] using Ne.symm same), invariant j]
          simp [List.mem_append, same]
      · simp only [bind_ok] at advanced
        cases Result.ok_injective advanced
/-- An emitted tuple comes from a literal definition in a different block
and names the sole block and first position reported by the use scan. -/
def MoveFrom (blocks : List ssa.SsaBlock) (sites : List UseSite) (move : Move) : Prop :=
  ∃ (origin : Usize) (body : ssa.SsaBlock),
    blocks[origin.val]? = some body ∧
    .ConstLiteral move.2.2.1 move.2.2.2 ∈ body.instrs.val ∧
    sites[move.2.2.1.val]? = some (.OneBlock move.1 move.2.1) ∧ origin ≠ move.1

/-- A skip flag is set exactly for a destination scheduled for insertion. -/
def MoveFlags (moves : List Move) (flags : List Bool) : Prop :=
  ∀ j, flags[j]? = some true ↔ ∃ move ∈ moves, move.2.2.1.val = j

private theorem move_flags_set {moves : List Move} {flags : List Bool}
    (agree : MoveFlags moves flags) (move : Move) (inside : move.2.2.1.val < flags.length) :
    MoveFlags (moves ++ [move]) (flags.set move.2.2.1.val true) := by
  intro j
  by_cases same : move.2.2.1.val = j
  · subst j
    rw [List.getElem?_set_self inside]
    exact ⟨fun _ => ⟨move, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩, fun _ => rfl⟩
  · rw [List.getElem?_set_ne same, agree j]
    simp only [List.mem_append, List.mem_singleton]
    grind

private theorem collect_block_moves {blocks : List ssa.SsaBlock}
    {sites : alloc.vec.Vec UseSite} {origin : Usize} {body : ssa.SsaBlock}
    {initialMoves moves : alloc.vec.Vec Move} {initialFlags flags : alloc.vec.Vec Bool}
    (row : blocks[origin.val]? = some body)
    (allowed : ∀ m ∈ initialMoves.val, MoveFrom blocks sites.val m)
    (bitmap : MoveFlags initialMoves.val initialFlags.val)
    (run : lower_rt.literal_placement.plan_loop1_loop0 ⟨body.instrs.deref, 0⟩ sites
      initialMoves initialFlags origin = ok (moves, flags)) :
    (∀ m ∈ moves.val, MoveFrom blocks sites.val m) ∧ MoveFlags moves.val flags.val := by
  unfold lower_rt.literal_placement.plan_loop1_loop0 at run
  let valid := fun (moves : alloc.vec.Vec Move) (flags : alloc.vec.Vec Bool) =>
    (∀ m ∈ moves.val, MoveFrom blocks sites.val m) ∧ MoveFlags moves.val flags.val
  refine loop_partial _
    (fun (iter, moves, flags) => iter.slice = body.instrs.deref ∧ valid moves flags)
    (fun (moves, flags) => valid moves flags) ?_ _ ⟨rfl, allowed, bitmap⟩ _ run
  rintro ⟨⟨slice, index⟩, plan, skip⟩ ⟨sameSlice, planOK, skipOK⟩
  change slice = body.instrs.deref at sameSlice
  subst slice
  constructor
  · intro output stopped
    simp only [lower_rt.literal_placement.plan_loop1_loop0.body,
      core.slice.iter.IteratorSliceIter.next] at stopped
    split at stopped
    · rename_i inside
      simp only [bind_ok] at stopped
      generalize hit : body.instrs.deref[index]'inside = instruction at stopped
      cases instruction <;> try cases Result.ok_injective stopped
      rename_i value lit
      simp only [lift, bind_ok] at stopped
      obtain ⟨found, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      cases found <;> try cases Result.ok_injective stopped
      rename_i target first _
      change (if (origin != target) = true then _ else _) = _ at stopped
      split at stopped
      · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        obtain ⟨⟨_, _⟩, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
        cases Result.ok_injective stopped
      · cases Result.ok_injective stopped
    · simp only [bind_ok] at stopped
      cases Result.ok_injective stopped
      exact ⟨planOK, skipOK⟩
  · rintro ⟨next, output, bits⟩ advanced
    simp only [lower_rt.literal_placement.plan_loop1_loop0.body,
      core.slice.iter.IteratorSliceIter.next] at advanced
    split at advanced
    · rename_i inside
      simp only [bind_ok] at advanced
      generalize hit : body.instrs.deref[index]'inside = instruction at advanced
      have inRows : index < body.instrs.val.length := by
        simpa only [Slice.len_val, Slice.length, alloc.vec.Vec.deref, Slice.from_val] using inside
      have insideSlice : index < body.instrs.deref.val.length := by
        simpa only [Slice.len_val] using inside
      have indexed : body.instrs.val[index]'inRows = instruction := by
        have atSlice := (Slice.getElem_Nat_eq _ _ insideSlice).symm.trans hit
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using atSlice
      have appears : instruction ∈ body.instrs.val := by
        rw [← indexed]
        exact List.getElem_mem inRows
      cases instruction <;>
        try (cases Result.ok_injective advanced; exact ⟨rfl, planOK, skipOK⟩)
      rename_i value lit
      simp only [lift, bind_ok] at advanced
      obtain ⟨found, lookedUp, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases found <;> try (cases Result.ok_injective advanced; exact ⟨rfl, planOK, skipOK⟩)
      rename_i target first
      change (if (origin != target) = true then _ else _) = _ at advanced
      split at advanced
      · rename_i different
        obtain ⟨pushed, push, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨old, write⟩, opened, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨insideFlags, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        obtain ⟨nextEq, eq⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective advanced))
        obtain ⟨outEq, bitsEq⟩ := Prod.mk.inj eq
        subst next output bits
        have appended := push_ok _ _ _ push
        have ⟨siteIn, siteAt⟩ := vidx_ok _ _ _ lookedUp
        have source : MoveFrom blocks sites.val (target, first, value, lit) := by
          refine ⟨origin, body, row, appears, ?_, bne_iff_ne.mp different⟩
          simpa only [cast_usize] using
            (List.getElem?_eq_getElem siteIn).trans (congrArg some siteAt.symm)
        refine ⟨rfl, ?_, ?_⟩
        · intro m hm
          rw [appended, List.mem_append, List.mem_singleton] at hm
          exact hm.elim (planOK m) (fun same => same ▸ source)
        · rw [alloc.vec.Vec.set_val_eq, cast_usize, appended]
          exact move_flags_set skipOK _ (by simpa only [cast_usize] using insideFlags)
      · cases Result.ok_injective advanced
        exact ⟨rfl, planOK, skipOK⟩
    · simp only [bind_ok] at advanced
      cases Result.ok_injective advanced

/-- A single-block site admits uses only in that block at or after the
position recorded by the scan. -/
def CoversUse (site : UseSite) (block : Usize) (position : Nat) : Prop :=
  match site with
  | .None => False
  | .OneBlock b first => b = block ∧ first.val ≤ position
  | .MultipleBlocks => True

private theorem markUse_preserves {site : UseSite} {block : Usize} {position : Nat}
    (covered : CoversUse site block position) (other first : Usize) :
    CoversUse (markUse other first site) block position := by
  cases site with
  | None => exact covered.elim
  | MultipleBlocks => trivial
  | OneBlock b index =>
    by_cases same : b = other
    · simpa only [markUse, ite_eq_left same] using covered
    · simp only [markUse, ite_eq_right same, CoversUse]

private theorem markUse_covers {site : UseSite} {block first : Usize}
    (earliest : ∀ b index, site = .OneBlock b index → b = block → index.val ≤ first.val) :
    CoversUse (markUse block first site) block first.val := by
  cases site with
  | None => exact ⟨rfl, le_rfl⟩
  | MultipleBlocks => trivial
  | OneBlock b index =>
    by_cases same : b = block
    · simpa only [markUse, ite_eq_left same, CoversUse] using
        And.intro same (earliest b index rfl same)
    · simp only [markUse, ite_eq_right same, CoversUse]

private theorem record_uses_covers {initial uses output} {block first : Usize}
    (run : lower_rt.literal_placement.record_uses initial uses block first = ok output)
    {v : ssa.ValId} {site : UseSite} (read : output.val[v.val]? = some site) :
    ∃ previous, initial.val[v.val]? = some previous ∧
      (∀ b i, CoversUse previous b i → CoversUse site b i) ∧
      (v ∈ uses.val → (∀ b index, previous = .OneBlock b index → b = block →
        index.val ≤ first.val) → CoversUse site block first.val) := by
  have computed := record_uses_lookup run v.val
  rw [read] at computed
  cases prior : initial.val[v.val]? with
  | none => simp [prior] at computed
  | some previous =>
    rw [prior, Option.map_some] at computed
    by_cases recorded : v.val ∈ uses.val.map (·.val)
    · rw [ite_eq_left recorded] at computed
      cases Option.some.inj computed
      exact ⟨previous, rfl, fun _ _ h => markUse_preserves h _ _, fun _ => markUse_covers⟩
    · rw [ite_eq_right recorded] at computed
      have same : site = previous := Option.some.inj computed
      subst site
      exact ⟨previous, rfl, fun _ _ h => h, fun used => (recorded (List.mem_map_of_mem used)).elim⟩

private def SitesBefore (sites : List UseSite) (block : Usize) (position : Nat) : Prop :=
  ∀ (j : Nat) (b first : Usize), sites[j]? = some (UseSite.OneBlock b first) →
    b.val < block.val ∨ b = block ∧ first.val < position

def CoversRead (sites : List UseSite) (block : Usize) (position : Nat)
    (value : ssa.ValId) : Prop :=
  ∀ site, sites[value.val]? = some site → CoversUse site block position

private theorem record_uses_before {initial uses output} {block first : Usize}
    (run : lower_rt.literal_placement.record_uses initial uses block first = ok output)
    (before : SitesBefore initial.val block first.val) :
    SitesBefore output.val block (first.val + 1) := by
  intro j b recordedAt read
  have updated := record_uses_lookup run j
  rw [read] at updated
  cases prior : initial.val[j]? with
  | none => simp [prior] at updated
  | some previous =>
    rw [prior, Option.map_some] at updated
    have inherited (read : initial.val[j]? = some (.OneBlock b recordedAt)) :
        b.val < block.val ∨ b = block ∧ recordedAt.val < first.val + 1 := by
      rcases before j b recordedAt read with earlier | ⟨same, earlier⟩
      · exact .inl earlier
      · exact .inr ⟨same, by omega⟩
    split at updated
    · cases previous with
      | None =>
        obtain ⟨rfl, rfl⟩ := UseSite.OneBlock.inj (Option.some.inj updated)
        exact .inr ⟨rfl, Nat.lt_succ_self _⟩
      | MultipleBlocks => cases Option.some.inj updated
      | OneBlock priorBlock position =>
        simp only [markUse] at updated
        split at updated
        · exact inherited (prior.trans (congrArg some (Option.some.inj updated).symm))
        · cases Option.some.inj updated
    · exact inherited (prior.trans (congrArg some (Option.some.inj updated).symm))

private theorem record_uses_keeps {initial uses output} {block first : Usize}
    (run : lower_rt.literal_placement.record_uses initial uses block first = ok output)
    {priorBlock : Usize} {position : Nat} {value : ssa.ValId}
    (covered : CoversRead initial.val priorBlock position value) :
    CoversRead output.val priorBlock position value := by
  intro site read
  obtain ⟨previous, found, retains, _⟩ := record_uses_covers run read
  exact retains priorBlock position (covered previous found)

private theorem record_uses_records {initial uses output} {block first : Usize}
    (run : lower_rt.literal_placement.record_uses initial uses block first = ok output)
    (before : SitesBefore initial.val block first.val)
    {value : ssa.ValId} (used : value ∈ uses.val) :
    CoversRead output.val block first.val value := by
  intro site read
  obtain ⟨previous, found, _, records⟩ := record_uses_covers run read
  apply records used
  intro b index same sameBlock
  subst b previous
  rcases before value.val block index found with different | ⟨_, below⟩
  · exact (Nat.lt_irrefl _ different).elim
  · omega

private def SiteOrigins (site : List UseSite) (origin : Nat → Usize → Usize → Prop) : Prop :=
  ∀ j b i, site[j]? = some (.OneBlock b i) → origin j b i

private theorem record_uses_origin {initial uses output} {block first : Usize}
    (run : lower_rt.literal_placement.record_uses initial uses block first = ok output)
    {origin : Nat → Usize → Usize → Prop} (old : SiteOrigins initial.val origin)
    (new : ∀ j ∈ uses.val.map (·.val), origin j block first) :
    SiteOrigins output.val origin := by
  intro j b i present
  have lookup := record_uses_lookup run j
  rw [present] at lookup
  cases prior : initial.val[j]? with
  | none => simp [prior] at lookup
  | some previous =>
    rw [prior, Option.map_some] at lookup
    split at lookup
    · rename_i membership
      cases previous with
      | None =>
        obtain ⟨rfl, rfl⟩ := UseSite.OneBlock.inj (Option.some.inj lookup)
        exact new j membership
      | MultipleBlocks => cases Option.some.inj lookup
      | OneBlock recorded atPosition =>
        simp only [markUse] at lookup
        split at lookup
        · exact old j b i (prior.trans (congrArg some (Option.some.inj lookup).symm))
        · cases Option.some.inj lookup
    · exact old j b i (prior.trans (congrArg some (Option.some.inj lookup).symm))

private abbrev enumerated {α : Type} (slice : Slice α) (index : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α) :=
  ⟨⟨slice, index.val⟩, index⟩

private theorem enumerate_next {α : Type} {slice : Slice α} {i : Usize} {entry next}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter α) (enumerated slice i) = ok (entry, next)) :
    (entry = none ∧ slice.val.length ≤ i.val) ∨
      ∃ (item : α) (j : Usize), entry = some (i, item) ∧
        slice.val[i.val]? = some item ∧ next = enumerated slice j ∧ j.val = i.val + 1 := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next] at run
  split at run
  · rename_i inside
    simp only [bind_ok] at run
    obtain ⟨j, inc, result⟩ := (bind_eq_ok _ _ _).mp run
    have succ := add1_ok _ _ inc
    obtain ⟨resultEntry, resultIter⟩ := Prod.mk.inj (Result.ok_injective result)
    exact .inr ⟨_, j, resultEntry.symm, List.getElem?_eq_getElem inside,
      by cases resultIter; rw [← succ], succ⟩
  · rename_i outside
    simp only [bind_ok] at run
    exact .inl ⟨(Prod.mk.inj (Result.ok_injective run)).1.symm, Nat.le_of_not_gt outside⟩

def InstructionUses (block : ssa.SsaBlock) (index : Nat) (value : ssa.ValId) : Prop :=
  ∃ instruction uses, block.instrs.val[index]? = some instruction ∧
    BeamcCore.Opt.lower_rt.instr_uses instruction (alloc.vec.Vec.new _) = ok uses ∧ value ∈ uses.val

def TerminatorUses (block : ssa.SsaBlock) (value : ssa.ValId) : Prop :=
  ∃ uses, BeamcCore.Opt.lower_rt.term_uses block.term (alloc.vec.Vec.new _) = ok uses ∧ value ∈ uses.val

def UseAt (blocks : List ssa.SsaBlock) (value : Nat) (block first : Usize) : Prop :=
  ∃ row, blocks[block.val]? = some row ∧
    ∃ v : ssa.ValId, v.val = value ∧
      (InstructionUses row first.val v ∨
        first.val = row.instrs.val.length ∧ TerminatorUses row v)

private def RetainsUses (before after : List UseSite) : Prop :=
  ∀ b i v, CoversRead before b i v → CoversRead after b i v

def InstructionScan (sites : List UseSite) (block : Usize) (body : ssa.SsaBlock)
    (i : Nat) : Prop :=
  ∀ instruction, body.instrs.val[i]? = some instruction →
    ∃ uses, BeamcCore.Opt.lower_rt.instr_uses instruction (alloc.vec.Vec.new _) = ok uses ∧
      ∀ v ∈ uses.val, CoversRead sites block i v

def TerminatorScan (sites : List UseSite) (block : Usize) (body : ssa.SsaBlock) : Prop :=
  ∃ uses, BeamcCore.Opt.lower_rt.term_uses body.term (alloc.vec.Vec.new _) = ok uses ∧
    ∀ v ∈ uses.val, CoversRead sites block body.instrs.val.length v

private theorem scan_instructions {block : Usize} {body : ssa.SsaBlock}
    {initial output : alloc.vec.Vec UseSite} {scratch remaining : alloc.vec.Vec ssa.ValId}
    {blocks : List ssa.SsaBlock} (atBlock : blocks[block.val]? = some body)
    (before : SitesBefore initial.val block 0)
    (origins : SiteOrigins initial.val (UseAt blocks))
    (run : lower_rt.literal_placement.plan_loop0_loop0 (enumerated body.instrs.deref 0#usize)
      initial scratch block = ok (output, remaining)) :
    SitesBefore output.val block body.instrs.val.length ∧ SiteOrigins output.val (UseAt blocks) ∧ RetainsUses initial.val output.val ∧
      ∀ i, InstructionScan output.val block body i := by
  unfold lower_rt.literal_placement.plan_loop0_loop0 at run
  let scanned (sites : alloc.vec.Vec UseSite) (k : Nat) :=
    SitesBefore sites.val block k ∧ SiteOrigins sites.val (UseAt blocks) ∧ RetainsUses initial.val sites.val ∧
      ∀ i < k, InstructionScan sites.val block body i
  refine loop_partial _
    (fun (iter, sites, _) => ∃ k, iter = enumerated body.instrs.deref k ∧
      k.val ≤ body.instrs.val.length ∧ scanned sites k.val)
    (fun (sites, _) => SitesBefore sites.val block body.instrs.val.length ∧
      SiteOrigins sites.val (UseAt blocks) ∧ RetainsUses initial.val sites.val ∧ ∀ i, InstructionScan sites.val block body i)
    ?_ _ ⟨0#usize, rfl, Nat.zero_le _, before, origins, fun _ _ _ h => h, by simp⟩ _ run
  rintro ⟨_, sites, uses⟩ ⟨k, rfl, bounded, before, origins, keeps, covered⟩
  have one result (run : lower_rt.literal_placement.plan_loop0_loop0.body block
      (enumerated body.instrs.deref k) sites uses = ok result) :
      match result with
      | .done (sites, _) => SitesBefore sites.val block body.instrs.val.length ∧
          SiteOrigins sites.val (UseAt blocks) ∧ RetainsUses initial.val sites.val ∧ ∀ i, InstructionScan sites.val block body i
      | .cont (iter, sites, _) => ∃ j, iter = enumerated body.instrs.deref j ∧
          j.val ≤ body.instrs.val.length ∧ scanned sites j.val := by
    simp only [lower_rt.literal_placement.plan_loop0_loop0.body] at run
    obtain ⟨⟨found, next⟩, taken, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases enumerate_next taken with ⟨rfl, finished⟩ | ⟨instruction, j, rfl, read, rfl, succ⟩
    · cases Result.ok_injective run
      have finish : k.val = body.instrs.val.length := by
        have endAt : body.instrs.val.length ≤ k.val := by
          simpa only [alloc.vec.Vec.deref, Slice.from_val] using finished
        omega
      refine ⟨by rwa [← finish], origins, keeps, ?_⟩
      intro i instruction present
      exact covered i (by rw [finish]; exact (List.getElem?_eq_some_iff.mp present).1) instruction present
    · have atInstruction : body.instrs.val[k.val]? = some instruction := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using read
      simp only [LiteralPlacementModel.clearUses, alloc.vec.Vec.deref_mut, lift, bind_ok] at run
      obtain ⟨collected, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨updated, recorded, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      refine ⟨j, rfl, by rw [succ]; exact (List.getElem?_eq_some_iff.mp atInstruction).1, ?_⟩
      change SitesBefore updated.val block j.val ∧ SiteOrigins updated.val (UseAt blocks) ∧ RetainsUses initial.val updated.val ∧ _
      refine ⟨by rw [succ]; exact record_uses_before recorded before,
        record_uses_origin recorded origins ?_,
        fun b i v old => record_uses_keeps recorded (keeps b i v old), ?_⟩
      · intro v member
        obtain ⟨id, read, rfl⟩ := List.mem_map.mp member
        refine ⟨body, atBlock, id, rfl, .inl ⟨instruction, collected, atInstruction, scanned, ?_⟩⟩
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using read
      intro i earlier actual present
      have beforeNext : i < k.val + 1 := succ ▸ earlier
      by_cases same : i < k.val
      · obtain ⟨args, computed, coveredArgs⟩ := covered i same actual present
        exact ⟨args, computed, fun v used => record_uses_keeps recorded (coveredArgs v used)⟩
      · have atIndex : i = k.val := by omega
        subst i
        have instrEq := Option.some.inj (present.symm.trans atInstruction)
        subst actual
        refine ⟨collected, scanned, fun v used => record_uses_records recorded before ?_⟩
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using used
  exact ⟨fun result run => by rcases result with ⟨_, _⟩; exact one _ run,
    fun result run => by rcases result with ⟨_, _, _⟩; exact one _ run⟩

def BlockUsesCovered (sites : List UseSite) (block : Usize)
    (body : ssa.SsaBlock) : Prop :=
  (∀ i, InstructionScan sites block body i) ∧ TerminatorScan sites block body

private theorem scan_blocks {blocks : alloc.vec.Vec ssa.SsaBlock}
    {initial output : alloc.vec.Vec UseSite} {scratch : alloc.vec.Vec ssa.ValId}
    (before : SitesBefore initial.val 0#usize 0)
    (origins : SiteOrigins initial.val (UseAt blocks.val))
    (run : lower_rt.literal_placement.plan_loop0 (enumerated blocks.deref 0#usize)
      initial scratch = ok output) :
    SiteOrigins output.val (UseAt blocks.val) ∧
      ∀ (b : Usize) body, blocks.val[b.val]? = some body → BlockUsesCovered output.val b body := by
  unfold lower_rt.literal_placement.plan_loop0 at run
  let covered (sites : alloc.vec.Vec UseSite) (k : Nat) :=
    ∀ (b : Usize) body, b.val < k → blocks.val[b.val]? = some body →
      BlockUsesCovered sites.val b body
  refine loop_partial _
    (fun (iter, sites, _) => ∃ k, iter = enumerated blocks.deref k ∧
      SitesBefore sites.val k 0 ∧ SiteOrigins sites.val (UseAt blocks.val) ∧ covered sites k.val)
    (fun (sites : alloc.vec.Vec UseSite) => SiteOrigins sites.val (UseAt blocks.val) ∧ ∀ (b : Usize) body, blocks.val[b.val]? = some body →
      BlockUsesCovered sites.val b body)
    ?_ _ ⟨0#usize, rfl, before, origins, fun _ _ impossible => (Nat.not_lt_zero _ impossible).elim⟩ _ run
  rintro ⟨_, sites, uses⟩ ⟨k, rfl, before, origins, coveredEarlier⟩
  have one result (run : lower_rt.literal_placement.plan_loop0.body
      (enumerated blocks.deref k) sites uses = ok result) :
      match result with
      | .done sites => SiteOrigins sites.val (UseAt blocks.val) ∧ ∀ (b : Usize) body, blocks.val[b.val]? = some body → BlockUsesCovered sites.val b body
      | .cont (iter, sites, _) => ∃ j, iter = enumerated blocks.deref j ∧
          SitesBefore sites.val j 0 ∧ SiteOrigins sites.val (UseAt blocks.val) ∧ covered sites j.val := by
    simp only [lower_rt.literal_placement.plan_loop0.body] at run
    obtain ⟨⟨found, next⟩, taken, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases enumerate_next taken with ⟨rfl, finished⟩ | ⟨body, j, rfl, read, rfl, succ⟩
    · cases Result.ok_injective run
      refine ⟨origins, ?_⟩
      intro b body present
      apply coveredEarlier b body _ present
      have endAt : blocks.val.length ≤ k.val := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using finished
      exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp present).1 endAt
    · have atBlock : blocks.val[k.val]? = some body := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using read
      simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default, bind_ok] at run
      obtain ⟨⟨updated, buffer⟩, scannedRows, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨bounded, updatedOrigins, retains, coversRows⟩ := scan_instructions atBlock before origins scannedRows
      simp only [LiteralPlacementModel.clearUses, alloc.vec.Vec.deref_mut, lift, bind_ok] at run
      obtain ⟨args, scannedTerm, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨final, recorded, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have termPosition : body.instrs.len.val = body.instrs.val.length := by simp
      refine ⟨j, rfl, ?_, record_uses_origin recorded updatedOrigins ?_, ?_⟩
      · intro v b first present
        have nextBound := record_uses_before recorded (by rwa [termPosition]) v b first present
        rw [succ]
        rcases nextBound with earlier | ⟨same, _⟩
        · exact .inl (by omega)
        · exact .inl (by rw [same]; omega)
      · intro v membership
        obtain ⟨id, read, rfl⟩ := List.mem_map.mp membership
        refine ⟨body, atBlock, id, rfl, .inr ⟨termPosition, args, scannedTerm, ?_⟩⟩
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using read
      · intro b block earlier present
        by_cases within : b.val < k.val
        · obtain ⟨rows, terminator⟩ := coveredEarlier b block within present
          refine ⟨?_, ?_⟩
          · intro i instruction atInstr
            obtain ⟨args, computed, uses⟩ := rows i instruction atInstr
            exact ⟨args, computed, fun v hv => record_uses_keeps recorded (retains b i v (uses v hv))⟩
          · obtain ⟨args, computed, uses⟩ := terminator
            exact ⟨args, computed, fun v hv => record_uses_keeps recorded (retains b _ v (uses v hv))⟩
        · have equal : b = k := UScalar.eq_of_val_eq (by omega)
          subst b
          have same := Option.some.inj (present.symm.trans atBlock)
          subst block
          refine ⟨?_, args, scannedTerm, ?_⟩
          · intro i instruction atInstr
            obtain ⟨args, computed, uses⟩ := coversRows i instruction atInstr
            exact ⟨args, computed, fun v hv => record_uses_keeps recorded (uses v hv)⟩
          · intro v use
            rw [← termPosition]
            exact record_uses_records recorded (by rwa [termPosition]) (by
              simpa only [alloc.vec.Vec.deref, Slice.from_val] using use)
  exact ⟨fun result run => one (.done result) run,
    fun result run => by rcases result with ⟨_, _, _⟩; exact one _ run⟩

private theorem collect_moves {blocks : alloc.vec.Vec ssa.SsaBlock}
    {sites : alloc.vec.Vec UseSite} {moves : alloc.vec.Vec Move} {initialFlags flags : alloc.vec.Vec Bool}
    (bitmap : MoveFlags [] initialFlags.val)
    (run : lower_rt.literal_placement.plan_loop1 (enumerated blocks.deref 0#usize) sites
      (alloc.vec.Vec.new Move) initialFlags = ok (moves, flags)) :
    (∀ m ∈ moves.val, MoveFrom blocks.val sites.val m) ∧ MoveFlags moves.val flags.val := by
  unfold lower_rt.literal_placement.plan_loop1 at run
  let valid := fun (moves : alloc.vec.Vec Move) (flags : alloc.vec.Vec Bool) =>
    (∀ m ∈ moves.val, MoveFrom blocks.val sites.val m) ∧ MoveFlags moves.val flags.val
  refine loop_partial _
    (fun (iter, moves, flags) => (∃ k, iter = enumerated blocks.deref k) ∧ valid moves flags)
    (fun (moves, flags) => valid moves flags) ?_ _ ⟨⟨_, rfl⟩, by simp, bitmap⟩ _ run
  rintro ⟨iter, plan, skip⟩ ⟨⟨index, rfl⟩, planOK, skipOK⟩
  have body result (run : lower_rt.literal_placement.plan_loop1.body sites
      (enumerated blocks.deref index) plan skip = ok result) :
      match result with
      | .done (output, flags) => valid output flags
      | .cont (iter, output, flags) =>
        (∃ k, iter = enumerated blocks.deref k) ∧ valid output flags := by
    simp only [lower_rt.literal_placement.plan_loop1.body] at run
    obtain ⟨⟨found, next⟩, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases enumerate_next scanned with ⟨rfl, _⟩ | ⟨block, j, rfl, read, rfl, _⟩
    · cases Result.ok_injective run
      exact ⟨planOK, skipOK⟩
    · simp only [LiteralPlacementModel.iterVec, core.slice.Slice.iter, bind_ok] at run
      obtain ⟨⟨output, flags⟩, collected, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      have row : blocks.val[index.val]? = some block := by
        simpa only [alloc.vec.Vec.deref, Slice.from_val] using read
      exact ⟨⟨j, rfl⟩, collect_block_moves row planOK skipOK collected⟩
  exact ⟨fun result run => by rcases result with ⟨_, _⟩; exact body _ run,
    fun result run => by rcases result with ⟨_, _, _⟩; exact body _ run⟩

/-- The actual planner returns ordered moves and a consistent skip bitmap.
Its origin and target evidence is indexed by the actual use scan. -/
private theorem plan_moves_with_sites {f : ssa.SsaFunction} {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : lower_rt.literal_placement.has_large_pool f = ok true)
    (run : lower_rt.literal_placement.plan f = ok (moves, flags)) :
    ∃ sites : alloc.vec.Vec UseSite,
      SiteOrigins sites.val (UseAt f.blocks.val) ∧
      (∀ (b : Usize) body, f.blocks.val[b.val]? = some body → BlockUsesCovered sites.val b body) ∧
      (∀ move ∈ moves.val, MoveFrom f.blocks.val sites.val move) ∧
      MoveFlags moves.val flags.val ∧
      moves.val.Pairwise (fun first second => LiteralPlacementModel.moveLE first second) := by
  simp only [lower_rt.literal_placement.plan, large, bind_ok, ite_true,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] at run
  obtain ⟨initial, initialized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sites, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initialFlags, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨unsorted, skip⟩, generated, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
  obtain ⟨ordered, sorted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨eqMoves, eqFlags⟩ := Prod.mk.inj (Result.ok_injective run)
  subst moves flags
  have allFalse : MoveFlags [] initialFlags.val := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      f.val_types.len false rfl
    rw [resized] at spec
    have contents : initialFlags.val = List.replicate f.val_types.len.val false := by
      simpa [List.resize] using (WP.spec_ok initialFlags).mp spec
    intro j
    rw [contents, List.getElem?_replicate]
    split <;> simp
  obtain ⟨origins, bitmap⟩ := collect_moves allFalse generated
  have perm := LiteralPlacementModel.sortMoves_permutation sorted
  have noSites (j : Nat) (b i : Usize) : initial.val[j]? ≠ some (.OneBlock b i) := by
    have spec := alloc.vec.Vec.resize_spec
      lower_rt.literal_placement.UseSite.Insts.CoreCloneClone (alloc.vec.Vec.new UseSite)
      f.val_types.len .None rfl
    rw [initialized] at spec
    have contents : initial.val = List.replicate f.val_types.len.val UseSite.None := by
      simpa [List.resize] using (WP.spec_ok initial).mp spec
    intro read
    rw [contents, List.getElem?_replicate] at read
    split at read <;> cases read
  obtain ⟨recorded, covered⟩ := scan_blocks (fun j b i h => (noSites j b i h).elim)
    (fun j b i h => (noSites j b i h).elim) scanned
  refine ⟨sites, recorded, covered, ?_, ?_, LiteralPlacementModel.sortMoves_ordered sorted⟩
  · intro move membership
    exact origins move (perm.mem_iff.mp membership)
  · intro j
    rw [bitmap j]
    exact ⟨fun ⟨m, hm, h⟩ => ⟨m, perm.mem_iff.mpr hm, h⟩,
      fun ⟨m, hm, h⟩ => ⟨m, perm.mem_iff.mp hm, h⟩⟩

theorem plan_moves {f : ssa.SsaFunction} {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : lower_rt.literal_placement.has_large_pool f = ok true)
    (run : lower_rt.literal_placement.plan f = ok (moves, flags)) :
    ∃ sites : alloc.vec.Vec UseSite,
      (∀ (b : Usize) body, f.blocks.val[b.val]? = some body → BlockUsesCovered sites.val b body) ∧
      (∀ move ∈ moves.val, MoveFrom f.blocks.val sites.val move) ∧
      MoveFlags moves.val flags.val ∧
      moves.val.Pairwise (fun first second => LiteralPlacementModel.moveLE first second) := by
  obtain ⟨sites, _, covered, origins, bitmap, order⟩ := plan_moves_with_sites large run
  exact ⟨sites, covered, origins, bitmap, order⟩

/-- Every moved literal has an actual first read at its planned position. -/
theorem move_first_read {f : ssa.SsaFunction} {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : lower_rt.literal_placement.has_large_pool f = ok true)
    (run : lower_rt.literal_placement.plan f = ok (moves, flags))
    {move : Move} (planned : move ∈ moves.val) :
    UseAt f.blocks.val move.2.2.1.val move.1 move.2.1 := by
  obtain ⟨_, atSite, _, origins, _, _⟩ := plan_moves_with_sites large run
  obtain ⟨_, _, _, _, point, _⟩ := origins move planned
  exact atSite _ _ _ point

/-- The planner places a moved definition no later than every use of its value.
This includes a value first read by the target block's terminator. -/
theorem move_reads {f : ssa.SsaFunction} {moves : alloc.vec.Vec Move} {flags : alloc.vec.Vec Bool}
    (large : lower_rt.literal_placement.has_large_pool f = ok true)
    (run : lower_rt.literal_placement.plan f = ok (moves, flags))
    {move : Move} (planned : move ∈ moves.val)
    {b : Usize} {body : ssa.SsaBlock} (row : f.blocks.val[b.val]? = some body) :
    (∀ i, InstructionUses body i move.2.2.1 → move.1 = b ∧ move.2.1.val ≤ i) ∧
    (TerminatorUses body move.2.2.1 → move.1 = b ∧ move.2.1.val ≤ body.instrs.val.length) := by
  obtain ⟨_, uses, origins, _, _⟩ := plan_moves large run
  obtain ⟨_, _, _, _, site, _⟩ := origins move planned
  have ⟨instructions, terminator⟩ := uses b body row
  constructor
  · rintro i ⟨instruction, uses, found, collected, member⟩
    obtain ⟨computed, ran, contains⟩ := instructions i instruction found
    cases Result.ok_injective (collected.symm.trans ran)
    exact contains _ member _ site
  · rintro ⟨uses, collected, member⟩
    obtain ⟨computed, ran, contains⟩ := terminator
    cases Result.ok_injective (collected.symm.trans ran)
    exact contains _ member _ site

end BeamcProofs.Sim.SsaToMach.LowerRtLiteralPlan
