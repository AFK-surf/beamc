import BeamcProofs.Opt.Extracted.SroaScope
/-
  One call edit keeps definitions unique and reads in scope.

  The edited caller defines the caller's values, except the tuple, which the
  redirected call replaces by fresh results, and the dropped projections'
  destinations. So its definitions stay unique (`CallEdit.unique_defs`). A
  read of a kept instruction is either the caller's read, whose definition
  is kept at the count of kept instructions before it, or a dropped
  destination's result, defined by the redirected call: the call comes before
  the projection, which reads its tuple, and the projection comes before the
  read (`CallEdit.scoped`). The edited caller has no more edges than the
  caller, so it keeps every dominance. A tuple used only by in-range
  projections stays so (`CallEdit.recorded`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions PathAvoids)
open SinkLayout (UniqueDefs Defines DefBefore Scoped BlockEdge Reach Dom)

/-- Replacing one element of a list replaces its images in the flattening. -/
theorem flatMap_set_count {α β : Type} [BEq β] {xs : List α} {i : Nat} {x y : α} (f : α → List β)
    (at_ : xs[i]? = some x) (a : β) :
    ((xs.set i y).flatMap f).count a + (f x).count a = (xs.flatMap f).count a + (f y).count a := by
  induction xs generalizing i with
  | nil => simp at at_
  | cons z rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
      subst at_
      simp [List.count_append]
      omega
    | succ i =>
      have step := ih (by simpa using at_)
      simp [List.count_append]
      omega

theorem flatMap_sublist_pointwise {α β γ : Type} {xs : List α} {ys : List β} {f : α → List γ} {g : β → List γ}
    (lengths : xs.length = ys.length) (each : ∀ (j : Nat) (x : α) (y : β), xs[j]? = some x → ys[j]? = some y → (f x).Sublist (g y)) :
    (xs.flatMap f).Sublist (ys.flatMap g) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    cases ys with
    | nil => simp at lengths
    | cons y others =>
      simp only [List.flatMap_cons]
      exact (each 0 x y rfl rfl).append
        (ih (by simpa using lengths) fun j x y at_ at' => each (j + 1) x y (by simpa using at_) (by simpa using at'))

theorem avoid_of_unreached {g : ssa.SsaFunction} {a b : Nat} (unreached : ¬ Reach g a) (path : Reach g b) :
    PathAvoids (BlockEdge g) a 0 b := by
  induction path with
  | refl => exact .refl
  | tail earlier step ih => exact ih.tail ⟨step, fun same => unreached (same ▸ earlier.tail step)⟩

/-- A dominator of a reached block is reached. -/
theorem reach_of_dom {g : ssa.SsaFunction} {a b : Nat} (reached : Reach g b) (dominates : Dom g a b) : Reach g a := by
  rcases dominates with root | blocked
  · rw [root]
    exact .refl
  · by_contra unreached
    exact blocked (avoid_of_unreached unreached reached)

theorem keptBy_of_not_get {t : ssa.ValId} {x : ssa.SsaInstr} (notGet : ∀ d s i, x ≠ .TupleGet d s i) :
    KeptBy t x = true := by
  unfold KeptBy
  split
  next d s i => exact (notGet d s i rfl).elim
  next => rfl

/-- Program order composes. -/
theorem order_trans {g : ssa.SsaFunction} {a m b ka km k : Nat} (reached : Reach g b)
    (first : (a = m ∧ ka < km) ∨ (a ≠ m ∧ Dom g a m)) (second : (m = b ∧ km < k) ∨ (m ≠ b ∧ Dom g m b)) :
    (a = b ∧ ka < k) ∨ (a ≠ b ∧ Dom g a b) := by
  rcases first with ⟨rfl, lt1⟩ | ⟨ne1, dom1⟩ <;> rcases second with ⟨rfl, lt2⟩ | ⟨ne2, dom2⟩
  · exact .inl ⟨rfl, by omega⟩
  · exact .inr ⟨ne2, dom2⟩
  · exact .inr ⟨ne1, dom1⟩
  · by_cases same : a = b
    · subst same
      exact (ne2 (SinkLayout.dom_antisymm reached dom2 dom1)).elim
    · exact .inr ⟨same, FullPassSound.Gvn.DominatesFrom.trans dom1 dom2⟩

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

section Edit

variable (edit : CallEdit before after gi fi wid arity tuple)
include edit

theorem CallEdit.updated_row {j : Nat} {original : ssa.SsaBlock} (at_ : edit.caller.blocks.val[j]? = some original) :
    ∃ row, edit.updated.blocks.val[j]? = some row ∧ row.params = original.params := by
  obtain ⟨length, _, _⟩ := edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have inside : j < edit.updated.blocks.val.length := by
    rw [length]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨row, rowAt⟩ : ∃ row, edit.updated.blocks.val[j]? = some row := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨original', originalAt', params, _⟩ := edit.row_shape rowAt
  rw [at_] at originalAt'
  cases Option.some.inj originalAt'
  exact ⟨row, rowAt, params⟩

/-- The call defines the tuple. -/
theorem CallEdit.defines_tuple : Defines edit.caller tuple edit.block.val (some edit.index.val) := by
  obtain ⟨ids, callee, one, shape⟩ := edit.onlyResult
  exact ⟨edit.old, edit.original, edit.oldAt, edit.originalAt, by simp [shape, verifierDestinations, one]⟩

/-- **A call edit keeps definitions unique.** -/
theorem CallEdit.unique_defs (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller) (room : Room after) :
    UniqueDefs edit.updated := by
  let old' : ssa.SsaBlock := { edit.old with instrs := edit.old.instrs.set edit.index edit.newCall }
  have replacedVal : edit.replaced.val = edit.caller.blocks.val.set edit.block.val old' := by
    rw [edit.replacedShape, alloc.vec.Vec.set_val_eq, edit.current_blocks]
  obtain ⟨ids, callee, one, shape⟩ := edit.onlyResult
  have resultsNodup : edit.results.val.Nodup := by
    apply List.Nodup.of_map (fun v : ssa.ValId => v.val)
    have ranged : edit.results.val.map (fun v : ssa.ValId => v.val) =
        List.range' edit.caller.val_types.val.length edit.results.val.length := by
      apply List.ext_getElem?
      intro j
      simp only [List.getElem?_map]
      cases at_ : edit.results.val[j]? with
      | none =>
        have outside := List.getElem?_eq_none_iff.mp at_
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      | some w =>
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        obtain ⟨_, _, idsVal⟩ := edit.current_shape
        have bound := edit.caller_room room
        have count := edit.allocations.count
        rw [List.getElem?_range' inside, Option.map_some, idsVal j w at_, Nat.mod_eq_of_lt (by omega)]
        simp
    rw [ranged]
    exact List.nodup_range'
  have combined : (edit.caller.blocks.val.flatMap verifierBlockDefinitions ++ edit.results.val).Nodup := by
    refine List.nodup_append.mpr ⟨unique, resultsNodup, fun a member b result same => ?_⟩
    subst same
    obtain ⟨row, rowMember, defined⟩ := List.mem_flatMap.mp member
    have := below row rowMember a defined
    obtain ⟨j, atJ⟩ := List.getElem?_of_mem result
    have := (edit.results_fresh room atJ).1
    omega
  have replacedNodup : (edit.replaced.val.flatMap verifierBlockDefinitions).Nodup := by
    rw [List.nodup_iff_count_le_one] at combined ⊢
    intro a
    have outer := flatMap_set_count verifierBlockDefinitions (y := old') edit.oldAt a
    have inner := flatMap_set_count verifierDestinations (y := edit.newCall) edit.originalAt a
    rw [← replacedVal] at outer
    have defsOld : verifierBlockDefinitions edit.old =
        edit.old.params.val ++ edit.old.instrs.val.flatMap verifierDestinations := rfl
    have defsOld' : verifierBlockDefinitions old' =
        edit.old.params.val ++ (edit.old.instrs.val.set edit.index.val edit.newCall).flatMap verifierDestinations := by
      simp [old', verifierBlockDefinitions, alloc.vec.Vec.set_val_eq]
    have origDests : verifierDestinations edit.original = [tuple] := by
      rw [shape]; simp [verifierDestinations, one]
    have newDests : verifierDestinations edit.newCall = edit.results.val := rfl
    rw [defsOld, defsOld', List.count_append, List.count_append] at outer
    rw [origDests, newDests] at inner
    have bound := combined a
    rw [List.count_append] at bound
    omega
  refine List.Nodup.sublist ?_ replacedNodup
  obtain ⟨length, _, _⟩ := edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have replacedLength : edit.replaced.val.length = edit.caller.blocks.val.length := by
    rw [replacedVal, List.length_set]
  refine flatMap_sublist_pointwise (by rw [length, replacedLength]) fun j row r at_ at' => ?_
  obtain ⟨original, originalAt, params, _, lengthEq, pointwise⟩ := edit.row_shape at_
  obtain ⟨original', originalAt', rShape, rSource⟩ := edit.replaced_source at'
  rw [originalAt] at originalAt'
  cases Option.some.inj originalAt'
  have sameDests : row.instrs.val.flatMap verifierDestinations =
      ((edit.source j original).filter (KeptBy tuple)).flatMap verifierDestinations := by
    apply flatMap_of_map
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map]
    cases at_ : ((edit.source j original).filter (KeptBy tuple))[k]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp at_
      rw [List.getElem?_eq_none (by omega)]
    | some x =>
      obtain ⟨x', at'', subst⟩ := pointwise k x at_
      rw [at'', Option.map_some, Option.map_some, (subst_shape subst).1]
  unfold verifierBlockDefinitions
  rw [params, sameDests, rShape, rSource]
  exact (List.Sublist.refl _).append ((List.filter_sublist).flatMap _)

/-- A read the edit does not replace keeps a definition before it. -/
theorem CallEdit.def_before_kept {b k : Nat} {original : ssa.SsaBlock} {v : ssa.ValId}
    (originalAt : edit.caller.blocks.val[b]? = some original) (notTuple : v ≠ tuple)
    (notDropped : ∀ i, ¬ Dropped edit.caller.blocks tuple v i)
    (before : DefBefore edit.caller v b k) :
    DefBefore edit.updated v b (keptBefore (KeptBy tuple) (edit.source b original) k) := by
  obtain ⟨b', p, defines, order⟩ := before
  cases p with
  | none =>
    obtain ⟨blk, atB', param⟩ := defines
    obtain ⟨row', rowAt', params⟩ := edit.updated_row atB'
    refine ⟨b', none, ⟨row', rowAt', params ▸ param⟩, ?_⟩
    rcases order with ⟨same, _⟩ | ⟨different, dom⟩
    · exact .inl ⟨same, fun _ none => by cases none⟩
    · exact .inr ⟨different, edit.dom dom⟩
  | some kd =>
    obtain ⟨blk, y, atB', atKd, vIn⟩ := defines
    have away : ¬ (b' = edit.block.val ∧ kd = edit.index.val) := by
      rintro ⟨rfl, rfl⟩
      rw [edit.oldAt] at atB'
      cases Option.some.inj atB'
      rw [edit.originalAt] at atKd
      cases Option.some.inj atKd
      obtain ⟨ids, callee, one, shape⟩ := edit.onlyResult
      rw [shape] at vIn
      simp [verifierDestinations, one] at vIn
      exact notTuple vIn
    have ySource := edit.source_at atKd away
    have yKept : KeptBy tuple y = true := by
      by_cases isGet : ∃ d i, y = .TupleGet d tuple i
      · obtain ⟨d, i, rfl⟩ := isGet
        simp only [verifierDestinations, List.mem_singleton] at vIn
        subst vIn
        exact (notDropped i ⟨blk, List.mem_of_getElem? atB', List.mem_of_getElem? atKd⟩).elim
      · unfold KeptBy
        split
        · rename_i d s i
          have different : s ≠ tuple := fun same => isGet ⟨d, i, by rw [same]⟩
          simp [different]
        · rfl
    obtain ⟨row', y', rowAt', atY', substY⟩ := edit.kept_instr atB' ySource yKept
    refine ⟨b', some (keptBefore (KeptBy tuple) (edit.source b' blk) kd),
      ⟨row', y', rowAt', atY', (subst_shape substY).1 ▸ vIn⟩, ?_⟩
    rcases order with ⟨same, lt⟩ | ⟨different, dom⟩
    · subst same
      rw [originalAt] at atB'
      cases Option.some.inj atB'
      exact .inl ⟨rfl, fun _ found => by
        cases found
        exact keptBefore_lt _ (lt kd rfl) ySource yKept⟩
    · exact .inr ⟨different, edit.dom dom⟩

/-- A dropped destination's result is defined, by the redirected call,
before every read of the destination. -/
theorem CallEdit.def_before_result (unique : UniqueDefs edit.caller) (inScope : Scoped edit.caller)
    {b k : Nat} {original : ssa.SsaBlock} (originalAt : edit.caller.blocks.val[b]? = some original)
    (reached : Reach edit.caller b) {v w : ssa.ValId} {i : U32}
    (dropped : Dropped edit.caller.blocks tuple v i) (atI : edit.results.val[i.val]? = some w)
    (before : DefBefore edit.caller v b k) :
    DefBefore edit.updated w b (keptBefore (KeptBy tuple) (edit.source b original) k) := by
  obtain ⟨rowG, memberG, getG⟩ := dropped
  obtain ⟨bg, atBg⟩ := List.getElem?_of_mem memberG
  obtain ⟨kg, atKg⟩ := List.getElem?_of_mem getG
  have definesG : Defines edit.caller v bg (some kg) := ⟨rowG, _, atBg, atKg, by simp [verifierDestinations]⟩
  obtain ⟨b', p, defines, order⟩ := before
  obtain ⟨rfl, rfl⟩ := SinkLayout.Defines.unique unique defines definesG
  have orderG : (b' = b ∧ kg < k) ∨ (b' ≠ b ∧ Dom edit.caller b' b) := by
    rcases order with ⟨same, lt⟩ | far
    · exact .inl ⟨same, lt kg rfl⟩
    · exact .inr far
  have reachedG : Reach edit.caller b' := by
    rcases orderG with ⟨same, _⟩ | ⟨_, dom⟩
    · exact same ▸ reached
    · exact reach_of_dom reached dom
  obtain ⟨usG, listedG, valG⟩ := tuple_get_uses v tuple i
  obtain ⟨b'', p'', definesT, orderT⟩ :=
    inScope b' rowG atBg reachedG kg _ usG atKg listedG tuple (by rw [valG]; simp)
  obtain ⟨rfl, rfl⟩ := SinkLayout.Defines.unique unique definesT edit.defines_tuple
  have orderC : (edit.block.val = b' ∧ edit.index.val < kg) ∨ (edit.block.val ≠ b' ∧ Dom edit.caller edit.block.val b') := by
    rcases orderT with ⟨same, lt⟩ | far
    · exact .inl ⟨same, lt _ rfl⟩
    · exact .inr far
  obtain ⟨row', y', rowAt', atY', substY⟩ := edit.kept_instr edit.oldAt edit.source_call rfl
  refine ⟨edit.block.val, some (keptBefore (KeptBy tuple) (edit.source edit.block.val edit.old) edit.index.val),
    ⟨row', y', rowAt', atY', ?_⟩, ?_⟩
  · rw [(subst_shape substY).1]
    exact List.mem_of_getElem? atI
  · rcases order_trans reached orderC orderG with ⟨same, lt⟩ | ⟨different, dom⟩
    · subst same
      rw [edit.oldAt] at originalAt
      cases Option.some.inj originalAt
      exact .inl ⟨rfl, fun _ found => by
        cases found
        exact keptBefore_lt _ lt edit.source_call rfl⟩
    · exact .inr ⟨different, edit.dom dom⟩

/-- **A call edit keeps reads in scope.** -/
theorem CallEdit.scoped (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller) (room : Room after)
    (recorded : Recorded edit.caller tuple arity) (inScope : Scoped edit.caller) : Scoped edit.updated := by
  intro b row at_ reachedU k' x' us' atK' listed v' member
  have reached := edit.reach reachedU
  obtain ⟨original, x, k, originalAt, srcAt, kept, rfl, subst⟩ := edit.updated_instr at_ atK'
  obtain ⟨xc, us, xcAt, listedX, listedXc, absent⟩ : ∃ xc us, original.instrs.val[k]? = some xc ∧
      opt.ir.instr_uses x (alloc.vec.Vec.new _) = ok us ∧ opt.ir.instr_uses xc (alloc.vec.Vec.new _) = ok us ∧
      tuple ∉ us.val := by
    by_cases atCall : b = edit.block.val ∧ k = edit.index.val
    · obtain ⟨rfl, rfl⟩ := atCall
      rw [edit.oldAt] at originalAt
      cases Option.some.inj originalAt
      rw [edit.source_call] at srcAt
      cases Option.some.inj srcAt
      have callKept : KeptBy tuple edit.original = true := by
        obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
        rw [shape]
        rfl
      obtain ⟨us, listedC, absent⟩ := recorded.reads (List.mem_of_getElem? edit.oldAt)
        (List.mem_of_getElem? edit.originalAt) callKept
      exact ⟨edit.original, us, edit.originalAt, by rw [edit.new_call_uses]; exact listedC, listedC, absent⟩
    · have xAt : original.instrs.val[k]? = some x := by
        unfold CallEdit.source at srcAt
        split at srcAt
        · rename_i atB
          rwa [List.getElem?_set_ne (fun same => atCall ⟨atB, same.symm⟩)] at srcAt
        · exact srcAt
      obtain ⟨us, listedC, absent⟩ := recorded.reads (List.mem_of_getElem? originalAt) (List.mem_of_getElem? xAt) kept
      exact ⟨x, us, xAt, listedC, listedC, absent⟩
  have reads := inScope b original originalAt reached k xc us xcAt listedXc
  obtain ⟨us'', listed'', mapped⟩ := SubstReads.instr_subst_uses_reads subst us listedX
  rw [listed] at listed''
  cases Result.ok_injective listed''
  rw [mapped] at member
  obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp member
  have before := reads v vIn
  have notTuple : v ≠ tuple := fun same => absent (same ▸ vIn)
  rcases edit.lookup_cases unique below room v with ⟨fixed, notDropped⟩ | ⟨i, w, dropped, atI, lookupW⟩
  · rw [fixed]
    exact edit.def_before_kept originalAt notTuple notDropped before
  · rw [lookupW]
    exact edit.def_before_result unique inScope originalAt reached dropped atI before

/-- **A tuple used only by in-range projections stays so.** -/
theorem CallEdit.recorded (unique : UniqueDefs edit.caller) (below : DefsBelow edit.caller) (room : Room after)
    {t : ssa.ValId} (small : t.val < edit.caller.val_types.val.length) (recorded : Recorded edit.caller t arity) :
    Recorded edit.updated t arity := by
  have back : ∀ u, edit.aliases.val[u.val]?.getD u = t → u = t := by
    intro u look
    rcases edit.lookup_cases unique below room u with ⟨fixed, _⟩ | ⟨i, w, _, atI, lookupW⟩
    · rw [fixed] at look
      exact look
    · rw [lookupW] at look
      subst look
      have := (edit.results_fresh room atI).1
      omega
  intro row member
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
  obtain ⟨original, originalAt, _, term, _, _⟩ := edit.row_shape atJ
  have recordedRow := recorded original (List.mem_of_getElem? originalAt)
  refine ⟨fun x' xMember => ?_, ?_⟩
  · obtain ⟨k', atK⟩ := List.getElem?_of_mem xMember
    obtain ⟨original', x, k, originalAt', srcAt, _, _, subst⟩ := edit.updated_instr atJ atK
    rw [originalAt] at originalAt'
    cases Option.some.inj originalAt'
    obtain ⟨xc, xcMember, relation⟩ : ∃ xc ∈ original.instrs.val, x = xc ∨ (x = edit.newCall ∧ xc = edit.original) := by
      rcases edit.source_member (List.mem_of_getElem? srcAt) with inOriginal | ⟨atB, isNew⟩
      · exact ⟨x, inOriginal, .inl rfl⟩
      · have oldAt := edit.oldAt
        rw [← atB, originalAt] at oldAt
        cases Option.some.inj oldAt
        exact ⟨edit.original, List.mem_of_getElem? edit.originalAt, .inr ⟨isNew, rfl⟩⟩
    have allowed := recordedRow.instructions xc xcMember
    by_cases isGet : ∃ d s i, x = .TupleGet d s i
    · obtain ⟨d, s, i, rfl⟩ := isGet
      have xcIs : xc = .TupleGet d s i := by
        rcases relation with same | ⟨isNew, _⟩
        · exact same.symm
        · simp [CallEdit.newCall] at isNew
      subst xcIs
      rw [subst_tuple_get_into subst]
      exact fun same => allowed (back s same)
    · have keptXc : KeptBy t xc = true := by
        rcases relation with rfl | ⟨_, rfl⟩
        · exact keptBy_of_not_get fun d s i same => isGet ⟨d, s, i, same⟩
        · obtain ⟨ids, callee, _, shape⟩ := edit.onlyResult
          rw [shape]
          rfl
      obtain ⟨us, listedXc, absent⟩ := recorded.reads (List.mem_of_getElem? originalAt) xcMember keptXc
      have listedX : opt.ir.instr_uses x (alloc.vec.Vec.new _) = ok us := by
        rcases relation with rfl | ⟨rfl, rfl⟩
        · exact listedXc
        · rw [edit.new_call_uses]
          exact listedXc
      obtain ⟨us', listed', mapped⟩ := SubstReads.instr_subst_uses_reads subst us listedX
      unfold AllowedTupleUse
      split
      · rename_i d s i
        obtain ⟨_, rfl⟩ := subst_tuple_get subst d s i rfl
        exact (isGet ⟨_, _, _, rfl⟩).elim
      · refine ⟨alloc.vec.Vec.new _, us', rfl, listed', fun found => ?_⟩
        rw [mapped] at found
        obtain ⟨u, uIn, look⟩ := List.mem_map.mp found
        exact absent (back u look ▸ uIn)
  · obtain ⟨initial, collected, empty, listedT, absent⟩ := recordedRow.terminator
    have : initial = alloc.vec.Vec.new ssa.ValId := alloc.vec.Vec.ext _ _ (by rw [empty]; rfl)
    subst this
    obtain ⟨us', listed', mapped⟩ := SubstReads.term_subst_uses_reads term collected listedT
    refine ⟨alloc.vec.Vec.new _, us', rfl, listed', fun found => ?_⟩
    rw [mapped] at found
    obtain ⟨u, uIn, look⟩ := List.mem_map.mp found
    exact absent (back u look ▸ uIn)

end Edit

end BeamcProofs.Opt.Extracted.Sroa
