import BeamcProofs.Sim.SsaToMach.MachLowerSafepoints
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Sim.SsaToMach.MachLowerStackMap

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach beamc_core
open MachLowerSafepoints
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok push_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

private abbrev Roots := alloc.vec.Vec abi.StackMapRoot
private abbrev RootRow := ssa.ValId × abi.GcRootKind

structure StackMapInputs where
  consts : Slice (Option U64)
  raw : Slice Bool
  webs : lower_rt.BsWebs
  webBase : U32
  locations : alloc.vec.Vec (Option witness.PhysLoc)
  saved : Slice I32

def WebRoot (base web : U32) (root : abi.StackMapRoot) : Prop :=
  ∃ offset : U32, offset.val = base.val + 32 * web.val ∧
    root = ⟨.StackSlot, .BinaryMatchBase, UScalar.hcast .I16 offset⟩

def ValueRoot (input : StackMapInputs) (cold : Bool) (id : ssa.ValId) (offset : I32) : Prop :=
  input.locations.val[id.val]? = some (some (.SpillSlot offset)) ∨
    ∃ reg, input.locations.val[id.val]? = some (some (.Reg reg)) ∧ cold = true ∧ 0 ≤ offset.val ∧
      input.saved.val[(UScalar.cast .Usize (reg &&& 63#u8)).val]? = some offset

/-- A LowerRt root row denotes either the web's match-state slot or the
value's spill or cold-save slot. Immediate and raw values contribute no root. -/
inductive ExpectedRoot (input : StackMapInputs) (cold : Bool) (row : RootRow) :
    abi.StackMapRoot → Prop where
  | web {web : U32} {root : abi.StackMapRoot}
      (lookup : lower_rt.BsWebs.of input.webs row.1 = ok web)
      (real : web ≠ lower_rt.BS_WEB_NONE)
      (slot : WebRoot input.webBase web root) : ExpectedRoot input cold row root
  | value {offset : I32}
      (lookup : lower_rt.BsWebs.of input.webs row.1 = ok lower_rt.BS_WEB_NONE)
      (boxed : input.raw.val[row.1.val]? = some false)
      (nonconstant : input.consts.val[row.1.val]? = some none)
      (slot : ValueRoot input cold row.1 offset) :
      ExpectedRoot input cold row ⟨.StackSlot, row.2, IScalar.cast .I16 offset⟩

private theorem web_root_unique {base web : U32} {first second : abi.StackMapRoot}
    (a : WebRoot base web first) (b : WebRoot base web second) : first = second := by
  obtain ⟨off, atOff, rfl⟩ := a
  obtain ⟨other, atOther, rfl⟩ := b
  have equal := UScalar.eq_of_val_eq (atOff.trans atOther.symm)
  rw [equal]

private theorem actual_web {input : StackMapInputs} {cold : Bool} {row : RootRow}
    {web : U32} {root : abi.StackMapRoot}
    (lookup : lower_rt.BsWebs.of input.webs row.1 = ok web)
    (real : web ≠ lower_rt.BS_WEB_NONE) :
    ExpectedRoot input cold row root ↔ WebRoot input.webBase web root := by
  constructor
  · intro expected
    cases expected with
    | web oldLookup _ slot =>
      cases Result.ok_injective (oldLookup.symm.trans lookup)
      exact slot
    | value sentinel _ _ _ => exact False.elim (real (Result.ok_injective (lookup.symm.trans sentinel)))
  · exact .web lookup real

private theorem value_root_unique {input : StackMapInputs} {cold : Bool} {id : ssa.ValId}
    {a b : I32} (first : ValueRoot input cold id a) (second : ValueRoot input cold id b) :
    a = b := by
  rcases first with first | ⟨reg, first, _, _, firstOff⟩ <;>
    rcases second with second | ⟨other, second, _, _, secondOff⟩
  · simpa using first.symm.trans second
  · have impossible := first.symm.trans second
    simp at impossible
  · have impossible := first.symm.trans second
    simp at impossible
  · have regEq : reg = other := by simpa using first.symm.trans second
    subst other
    exact Option.some.inj (firstOff.symm.trans secondOff)

private theorem actual_value {input : StackMapInputs} {cold : Bool} {row : RootRow}
    {offset : I32} {root : abi.StackMapRoot}
    (lookup : lower_rt.BsWebs.of input.webs row.1 = ok lower_rt.BS_WEB_NONE)
    (raw : input.raw.val[row.1.val]? = some false)
    (nonconstant : input.consts.val[row.1.val]? = some none)
    (selected : ValueRoot input cold row.1 offset) :
    ExpectedRoot input cold row root ↔
      root = ⟨.StackSlot, row.2, IScalar.cast .I16 offset⟩ := by
  constructor
  · intro expected
    cases expected with
    | web source real _ => exact False.elim (real (Result.ok_injective (source.symm.trans lookup)))
    | value _ _ _ slot =>
      obtain rfl := value_root_unique slot selected
      rfl
  · rintro rfl
    exact .value lookup raw nonconstant selected

private def RecordedWebs (base : U32) (seen : Slice Bool) (roots : Roots) : Prop :=
  ∀ web : U32, seen.val[web.val]? = some true → ∃ root ∈ roots.val, WebRoot base web root

noncomputable def binaryRoots (roots : List abi.StackMapRoot) : List abi.StackMapRoot :=
  open Classical in
  roots.filter (fun root => decide (root.root_kind = .BinaryMatchBase))

private theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {y : β} (listed : List.Forall₂ R xs ys) (entry : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction listed with
  | nil => exact .cons entry .nil
  | cons related _ ih => exact .cons related ih

/-- A real match-state web selected by an SSA value lookup. -/
def SelectedWeb (input : StackMapInputs) (web : U32) : Prop :=
  ∃ id, lower_rt.BsWebs.of input.webs id = ok web ∧ web ≠ lower_rt.BS_WEB_NONE

/-- Every emitted match root has a distinct web tag. The tags allow the
scan invariant to hold independently of the eventual frame-offset cast. -/
private def WebSequence (input : StackMapInputs) (seen : Slice Bool) (roots : Roots) : Prop :=
  ∃ tags : List U32, tags.Nodup ∧
    (∀ web ∈ tags, seen.val[web.val]? = some true ∧ SelectedWeb input web) ∧
    List.Forall₂ (WebRoot input.webBase) tags (binaryRoots roots.val)

private theorem add_web {input : StackMapInputs} {web : U32} {before after : Roots} {seen seen' : Slice Bool}
    (recorded : RecordedWebs input.webBase seen before)
    (selected : SelectedWeb input web)
    (run : mach.record_match_root before seen input.webBase web = ok (after, seen')) :
    RecordedWebs input.webBase seen' after ∧
      (∀ root, root ∈ after.val ↔ root ∈ before.val ∨ WebRoot input.webBase web root) ∧
      (WebSequence input seen before → WebSequence input seen' after) := by
  have result := record_match_root_location run
  have ⟨_, _, real⟩ := selected
  rw [ite_eq_right real] at result
  obtain ⟨prior, atWeb, updated, appended⟩ := result
  have present : web.val < seen.val.length := (List.getElem?_eq_some_iff.mp atWeb).1
  have exactRoots : ∀ root, root ∈ after.val ↔ root ∈ before.val ∨ WebRoot input.webBase web root := by
    cases prior
    · simp only [Bool.false_eq_true, ite_false] at appended
      obtain ⟨offset, atOffset, appended⟩ := appended
      intro root
      rw [appended, List.mem_append, List.mem_singleton]
      constructor
      · exact fun h => h.imp_right (fun same => ⟨offset, atOffset, same⟩)
      · exact fun h => h.imp_right (fun model => web_root_unique model ⟨offset, atOffset, rfl⟩)
    · simp only [ite_true, eq_self] at appended
      obtain ⟨last, member, index⟩ := recorded web atWeb
      intro root
      rw [appended]
      refine ⟨Or.inl, ?_⟩
      rintro (kept | matched)
      · exact kept
      · rwa [web_root_unique matched index]
  refine ⟨?_, exactRoots, ?_⟩
  · intro other marked
    by_cases same : other = web
    · subst other
      cases prior
      · simp only [Bool.false_eq_true, ite_false] at appended
        obtain ⟨offset, atOffset, appended⟩ := appended
        exact ⟨_, by rw [appended]; simp, offset, atOffset, rfl⟩
      · have ⟨root, mem, indexed⟩ := recorded web atWeb
        exact ⟨root, (exactRoots root).mpr (.inl mem), indexed⟩
    · rw [updated, List.getElem?_set] at marked
      have different : web.val ≠ other.val := fun h => same (UScalar.eq_of_val_eq h.symm)
      simp only [ite_eq_right different] at marked
      obtain ⟨root, old, indexed⟩ := recorded other marked
      exact ⟨root, (exactRoots root).mpr (.inl old), indexed⟩
  · rintro ⟨tags, distinct, seenTags, roots⟩
    have newMark : seen'.val[web.val]? = some true := by
      rw [updated, List.getElem?_set_self present]
    have preserves : ∀ w ∈ tags, seen'.val[w.val]? = some true ∧ SelectedWeb input w := by
      intro w member
      refine ⟨?_, (seenTags w member).2⟩
      by_cases same : w = web
      · simpa only [same] using newMark
      · have different : web.val ≠ w.val := fun h => same (UScalar.eq_of_val_eq h.symm)
        rw [updated, List.getElem?_set, ite_eq_right different]
        exact (seenTags w member).1
    cases prior
    · simp only [Bool.false_eq_true, ite_false] at appended
      obtain ⟨offset, atOffset, emitted⟩ := appended
      have fresh : web ∉ tags := by
        intro old
        have wasMarked := (seenTags web old).1
        simp [atWeb] at wasMarked
      refine ⟨tags ++ [web], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨distinct, by simp, ?_⟩
        intro w member last lastMember same
        obtain rfl := List.mem_singleton.mp lastMember
        exact fresh (by simpa only [same] using member)
      · intro w member
        rcases List.mem_append.mp member with old | last
        · exact preserves w old
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨newMark, selected⟩
      · rw [emitted]
        unfold binaryRoots at roots ⊢
        rw [List.filter_append]
        simp only [List.filter_cons, List.filter_nil, decide_true, ite_true]
        exact forall₂_snoc roots ⟨offset, atOffset, rfl⟩
    · simp only [ite_true, eq_self] at appended
      exact ⟨tags, distinct, preserves, by simpa only [appended] using roots⟩

private theorem record_row {input : StackMapInputs} {cold : Bool} {row : RootRow}
    {web : U32} {skipRaw : Bool} {constant : Option U64}
    {before intermediate after : Roots} {seen seen' : Slice Bool}
    (recorded : RecordedWebs input.webBase seen before)
    (lookup : lower_rt.BsWebs.of input.webs row.1 = ok web)
    (matchRun : mach.record_match_root before seen input.webBase web = ok (intermediate, seen'))
    (rawRead : mach.skip_raw_root input.raw (UScalar.cast .Usize row.1) web = ok skipRaw)
    (readConst : input.consts.index_usize (UScalar.cast .Usize row.1) = ok constant)
    (valueRun : mach.record_value_root intermediate input.locations.deref input.saved
      (UScalar.cast .Usize row.1) row.2 (core.option.Option.is_some constant || skipRaw) cold =
        ok (true, after)) :
    RecordedWebs input.webBase seen' after ∧
      (∀ root, root ∈ after.val ↔ root ∈ before.val ∨ ExpectedRoot input cold row root) ∧
      (row.2 ≠ .BinaryMatchBase → WebSequence input seen before →
        WebSequence input seen' after) := by
  have valueSpec := record_value_root_location valueRun
  by_cases real : web ≠ lower_rt.BS_WEB_NONE
  · have rawTrue : skipRaw = true := by
      have test : (web != lower_rt.BS_WEB_NONE) = true := by
        simpa only [bne_iff_ne] using real
      apply Result.ok_injective
      simpa only [mach.skip_raw_root, ite_eq_left test] using rawRead.symm
    simp only [rawTrue, Bool.or_true, eq_self, ite_true] at valueSpec
    subst after
    obtain ⟨seenSound, exactRoots, tags⟩ := add_web recorded ⟨row.1, lookup, real⟩ matchRun
    exact ⟨seenSound, fun root => by rw [actual_web lookup real]; exact exactRoots root, fun _ => tags⟩
  · have sentinel : web = lower_rt.BS_WEB_NONE := Decidable.byContradiction real
    subst web
    have matchedSpec := record_match_root_location matchRun
    rw [ite_eq_left rfl] at matchedSpec
    obtain ⟨rfl, rfl⟩ := matchedSpec
    have rawIndex : input.raw.index_usize (UScalar.cast .Usize row.1) = ok skipRaw := by
      simpa [mach.skip_raw_root] using rawRead
    obtain ⟨rawBound, atRaw⟩ := sidx_ok _ _ _ rawIndex
    obtain ⟨constBound, atConst⟩ := sidx_ok _ _ _ readConst
    have rawAt : input.raw.val[row.1.val]? = some skipRaw := by
      rw [← cast_usize row.1, List.getElem?_eq_getElem rawBound, ← atRaw]
    have constAt : input.consts.val[row.1.val]? = some constant := by
      rw [← cast_usize row.1, List.getElem?_eq_getElem constBound, ← atConst]
    by_cases ignored : (core.option.Option.is_some constant || skipRaw) = true
    · rw [ite_eq_left ignored] at valueSpec
      subst after
      refine ⟨recorded, (fun root => ⟨Or.inl, fun h => h.elim id ?_⟩), fun _ => id⟩
      intro expected
      cases expected with
      | web atWeb real _ => exact False.elim (real (Result.ok_injective (atWeb.symm.trans lookup)))
      | value _ used nonconstant _ =>
        have rawFalse := Option.some.inj (rawAt.symm.trans used)
        have absent := Option.some.inj (constAt.symm.trans nonconstant)
        simp [rawFalse, absent, core.option.Option.is_some] at ignored
    · rw [ite_eq_right ignored] at valueSpec
      have flags := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true ignored)
      have absent : constant = none := by cases constant <;>
        simp_all [core.option.Option.is_some]
      obtain ⟨offset, appended, selected⟩ := valueSpec
      have actual : ValueRoot input cold row.1 offset := by
        simpa only [ValueRoot, cast_usize, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using selected
      have expected (root : abi.StackMapRoot) := actual_value (root := root) lookup (rawAt.trans (congrArg some flags.2))
        (constAt.trans (congrArg some absent)) actual
      refine ⟨?_, fun root => by rw [appended, List.mem_append, List.mem_singleton, expected root], ?_⟩
      · intro web marked
        obtain ⟨root, mem, slot⟩ := recorded web marked
        rw [appended]
        exact ⟨root, List.mem_append_left _ mem, slot⟩
      · rintro ordinary ⟨tags, distinct, marked, aligned⟩
        refine ⟨tags, distinct, marked, ?_⟩
        rw [appended]
        simpa [binaryRoots, List.filter_append, ordinary] using aligned

private theorem reset_web_seen {before after : alloc.vec.Vec Bool}
    (run : mach.map_safepoints_loop0_loop0 before 0#usize = ok after) :
    ∀ i : Nat, after.val[i]? ≠ some true := by
  unfold mach.map_safepoints_loop0_loop0 at run
  refine loop_success _
    (fun (seen, k) => ∀ i < k.val, seen.val[i]? ≠ some true)
    (fun seen => ∀ i : Nat, seen.val[i]? ≠ some true)
    ?_ ?_ _ _ (by simp) run
  · rintro ⟨seen, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.map_safepoints_loop0_loop0.body] at step
    split at step
    · obtain ⟨⟨old, put⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ old put read
      have inc := add1_ok _ _ advance
      intro i latest
      change i < nextIndex.val at latest
      rw [alloc.vec.Vec.set_val_eq]
      by_cases old : i < k.val
      · rw [List.getElem?_set]
        simp only [ite_eq_right (show k.val ≠ i by omega)]
        exact invariant i old
      · have same : i = k.val := by omega
        subst i
        rw [List.getElem?_set_self inside]
        decide
    · cases Result.ok_injective step
  · rintro ⟨seen, k⟩ final invariant step
    simp only [mach.map_safepoints_loop0_loop0.body] at step
    split at step
    · iterate 2
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < seen.val.length at outside
      intro i someTrue
      have inside := (List.getElem?_eq_some_iff.mp someTrue).1
      exact invariant i (by omega) someTrue

private def RootPrefix (input : StackMapInputs) (cold : Bool) (rows : List RootRow)
    (roots : Roots) : Prop :=
  ∀ root, root ∈ roots.val ↔ ∃ row ∈ rows, ExpectedRoot input cold row root

def OrdinaryRootKinds (rows : List RootRow) : Prop :=
  ∀ row ∈ rows, row.2 ≠ .BinaryMatchBase

/-- The binary-match roots in an emitted safepoint correspond one-for-one
to a duplicate-free list of production web tags. -/
def DistinctWebRoots (input : StackMapInputs) (roots : List abi.StackMapRoot) : Prop :=
  ∃ tags : List U32, tags.Nodup ∧ (∀ web ∈ tags, SelectedWeb input web) ∧
    List.Forall₂ (WebRoot input.webBase) tags (binaryRoots roots)

private theorem webs_eta (w : lower_rt.BsWebs) : { web := w.web, count := w.count } = w := by
  cases w
  rfl

private theorem scan_roots {input : StackMapInputs} {cold flag : Bool}
    {rows : alloc.vec.Vec RootRow} {before after : alloc.vec.Vec Bool} {roots : Roots}
    (clear : ∀ i : Nat, before.val[i]? ≠ some true)
    (run : mach.map_safepoints_loop0_loop1 input.consts input.raw input.webs.web input.webs.count
      input.webBase input.locations input.saved flag before rows cold
      (alloc.vec.Vec.with_capacity _ rows.len) 0#usize = ok (true, after, roots)) :
    flag = true ∧ RootPrefix input cold rows.val roots ∧
      (OrdinaryRootKinds rows.val → DistinctWebRoots input roots.val) := by
  unfold mach.map_safepoints_loop0_loop1 at run
  refine loop_success _
    (fun (okFlag, seen, roots, k) => okFlag = true → flag = true ∧
      RecordedWebs input.webBase seen.slice roots ∧ RootPrefix input cold (rows.val.take k.val) roots ∧
      (OrdinaryRootKinds rows.val → WebSequence input seen.slice roots))
    (fun (okFlag, _, roots) => okFlag = true → flag = true ∧ RootPrefix input cold rows.val roots ∧
      (OrdinaryRootKinds rows.val → DistinctWebRoots input roots.val))
    ?_ ?_ _ _ ?_ run rfl
  · rintro ⟨okFlag, seen, roots, k⟩ ⟨needed, seen', roots', nextIndex⟩ invariant step
    simp only [mach.map_safepoints_loop0_loop1.body, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
    split at step
    · obtain ⟨⟨id, kind⟩, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨web, lookup, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨intermediate, outputSeen⟩, matchRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨raw, rawRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨constant, readConst, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨accepted, valueRoots⟩, valueRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change (okFlag && accepted) = true at good
      obtain ⟨oldOk, newOk⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨started, recorded, exactBefore, tags⟩ := invariant oldOk
      obtain ⟨inside, atRow⟩ := vidx_ok _ _ _ selected
      subst accepted
      have webLookup : lower_rt.BsWebs.of input.webs id = ok web := by
        exact (webs_eta input.webs) ▸ lookup
      obtain ⟨recorded', appended, tags'⟩ := record_row (row := (id, kind)) recorded
        webLookup matchRun rawRead readConst valueRun
      refine ⟨started, recorded', ?_, ?_⟩
      · intro root
        rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← atRow,
          appended, exactBefore]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨row, member, source⟩ | source)
          · exact ⟨row, .inl member, source⟩
          · exact ⟨(id, kind), .inr rfl, source⟩
        · rintro ⟨row, member | rfl, source⟩
          · exact .inl ⟨row, member, source⟩
          · exact .inr source
      · intro ordinary
        refine tags' (ordinary _ ?_) (tags ordinary)
        rw [atRow]
        exact List.getElem_mem inside
    · cases Result.ok_injective step
  · rintro ⟨okFlag, seen, roots, k⟩ ⟨flag', finalSeen, finalRoots⟩ invariant step
    simp only [mach.map_safepoints_loop0_loop1.body, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
    split at step
    · iterate 7
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < rows.val.length at outside
      intro good
      obtain ⟨started, _, correct, tags⟩ := invariant good
      refine ⟨started, by simpa only [List.take_of_length_le (le_of_not_gt outside)] using correct, ?_⟩
      intro ordinary
      obtain ⟨tags, distinct, tagged, aligned⟩ := tags ordinary
      exact ⟨tags, distinct, fun w member => (tagged w member).2, aligned⟩
  · intro good
    refine ⟨good, ?_, ?_, ?_⟩
    · intro web seen
      exact False.elim (clear web.val seen)
    · intro root
      simp [alloc.vec.Vec.with_capacity]
    · intro _
      exact ⟨[], List.nodup_nil, by simp, .nil⟩

/-- A generated table entry is tied to its actual cold-path decision and
contains exactly the roots selected by the LowerRt rows at that safepoint. -/
def SafepointRoots (f : ssa.SsaFunction) (input : StackMapInputs) (source : lower_rt.Safepoint)
    (target : mach.MachSafepoint) : Prop :=
  source.line = target.line ∧
    ∃ cold, mach.is_cold_safepoint f input.consts input.webs
      (UScalar.cast .Usize source.block) (UScalar.cast .Usize source.instr) = ok cold ∧
      RootPrefix input cold source.roots.val target.roots ∧
      (OrdinaryRootKinds source.roots.val → DistinctWebRoots input target.roots.val)

private theorem scan_safepoints {input : StackMapInputs} {f : ssa.SsaFunction}
    {points : alloc.vec.Vec lower_rt.Safepoint} {seen : alloc.vec.Vec Bool}
    {maps : alloc.vec.Vec mach.MachSafepoint}
    (run : mach.map_safepoints_loop0 points input.consts input.raw input.webs.web input.webs.count
      input.webBase input.locations input.saved f
      (alloc.vec.Vec.with_capacity _ points.len) 0#usize true seen = ok (maps, true)) :
    List.Forall₂ (SafepointRoots f input) points.val maps.val := by
  unfold mach.map_safepoints_loop0 at run
  refine loop_success _
    (fun (out, k, flag, _) => flag = true →
      List.Forall₂ (SafepointRoots f input) (points.val.take k.val) out.val)
    (fun (out, flag) => flag = true → List.Forall₂ (SafepointRoots f input) points.val out.val)
    ?_ ?_ _ _ (by simp [alloc.vec.Vec.with_capacity]) run rfl
  · rintro ⟨out, k, okFlag, seen⟩ ⟨next, nextIndex, flag, nextSeen⟩ invariant step
    simp only [mach.map_safepoints_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨point, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cold, classified, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cleared, reset, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨accepted, _, roots⟩, computed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, written, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change flag = true at good
      subst flag
      obtain ⟨priorOk, rootsExact, rootTags⟩ := scan_roots (input := input) (reset_web_seen reset) computed
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ atIndex
      have coldRun : mach.is_cold_safepoint f input.consts input.webs
          (UScalar.cast .Usize point.block) (UScalar.cast .Usize point.instr) = ok cold := by
        exact (webs_eta input.webs) ▸ classified
      change List.Forall₂ (SafepointRoots f input) (points.val.take nextIndex.val) next.val
      rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← selected, push_ok _ _ _ written]
      exact forall₂_snoc (invariant priorOk) ⟨rfl, cold, coldRun, rootsExact, rootTags⟩
    · cases Result.ok_injective step
  · rintro ⟨out, k, okFlag, seen⟩ ⟨maps, flag⟩ invariant step
    simp only [mach.map_safepoints_loop0.body, lift, bind_ok] at step
    split at step
    · iterate 6
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < points.val.length at outside
      intro good
      simpa only [List.take_of_length_le (le_of_not_gt outside)] using invariant good

/-- Every accepted production safepoint entry corresponds to the same indexed
LowerRt safepoint and has its full set of roots. -/
theorem map_safepoints_roots {low : lower_rt.LowFunction} {input : StackMapInputs} {frame : U32}
    {maps : alloc.vec.Vec mach.MachSafepoint}
    (run : mach.map_safepoints low input.consts input.raw input.webs input.webBase
      input.locations input.saved frame = ok (.Ok maps)) :
    List.Forall₂ (SafepointRoots low.ssa input) low.safepoints.val maps.val ∧
      frame ≤ mach.MAX_FRAME_BYTES := by
  simp only [mach.map_safepoints, lift, bind_ok] at run
  obtain ⟨seen, _, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨out, flag⟩, mapped, rest⟩ := (bind_eq_ok _ _ _).mp rest
  change (if flag then _ else _) = _ at rest
  by_cases accepted : flag = true
  · simp only [ite_eq_left accepted] at rest
    split at rest
    · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective impossible
    · rename_i bounded
      cases Result.ok_injective rest
      exact ⟨scan_safepoints (accepted ▸ mapped), le_of_not_gt bounded⟩
  · simp only [ite_eq_right accepted] at rest
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp rest
    cases Result.ok_injective impossible

/-- The three frame areas supplying GC roots lie within the selected frame.
Negative entries in the save table are the absent-register sentinel. -/
structure RootOffsetsFit (input : StackMapInputs) (frame : U32) : Prop where
  spill : ∀ (id : ssa.ValId) (offset : I32), input.locations.val[id.val]? = some (some (.SpillSlot offset)) →
    0 ≤ offset.val ∧ offset.val + 8 ≤ frame.val
  saved : ∀ (i : Nat) (offset : I32), input.saved.val[i]? = some offset → 0 ≤ offset.val →
    offset.val + 8 ≤ frame.val
  web : input.webBase.val + 32 * input.webs.count.val ≤ frame.val
  webIndex : ∀ id web, lower_rt.BsWebs.of input.webs id = ok web →
    web ≠ lower_rt.BS_WEB_NONE → web.val < input.webs.count.val

private theorem web_root_offset {input : StackMapInputs} {frame web : U32} {root : abi.StackMapRoot}
    (within : RootOffsetsFit input frame) (frameBound : frame ≤ mach.MAX_FRAME_BYTES)
    (selected : SelectedWeb input web) (rooted : WebRoot input.webBase web root) :
    root.reg_or_slot.val = (input.webBase.val + 32 * web.val : Nat) ∧
      root.reg_or_slot.val + 32 ≤ frame.val := by
  obtain ⟨id, lookup, real⟩ := selected
  obtain ⟨offset, atOffset, rfl⟩ := rooted
  have indexBound := within.webIndex id web lookup real
  have webBound := within.web
  have frameSafe : frame.val ≤ 32752 := by simpa [mach.MAX_FRAME_BYTES] using frameBound
  have castSpec := UScalar.hcast_inBounds_spec .I16 offset (by scalar_tac)
  have restored : (UScalar.hcast .I16 offset).val = offset.val := by
    simpa only [lift, WP.spec_ok] using castSpec
  change (UScalar.hcast .I16 offset).val = _ ∧ (UScalar.hcast .I16 offset).val + 32 ≤ frame.val
  rw [restored]
  exact ⟨by omega, by omega⟩

/-- Match-state root offsets are unique within each accepted safepoint. The
frame bound makes the stored offset injective on the selected web tags. -/
theorem DistinctWebRoots.unique_offsets {input : StackMapInputs} {frame : U32}
    {roots : List abi.StackMapRoot} (distinct : DistinctWebRoots input roots)
    (within : RootOffsetsFit input frame) (frameBound : frame ≤ mach.MAX_FRAME_BYTES) :
    ((binaryRoots roots).map fun root => root.reg_or_slot.val).Nodup := by
  obtain ⟨tags, tagNodup, selected, aligned⟩ := distinct
  have member_of_root {ts : List U32} {rs : List abi.StackMapRoot}
      (matched : List.Forall₂ (WebRoot input.webBase) ts rs) :
      ∀ r ∈ rs, ∃ w ∈ ts, WebRoot input.webBase w r := by
    induction matched with
    | nil => simp
    | cons related _ ih =>
      intro r member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨_, List.mem_cons_self, related⟩
      · obtain ⟨w, original, related⟩ := ih _ tail
        exact ⟨w, List.mem_cons_of_mem _ original, related⟩
  suffices ∀ {ts : List U32} {rs : List abi.StackMapRoot},
      List.Forall₂ (WebRoot input.webBase) ts rs →
      ts.Nodup → (∀ w ∈ ts, SelectedWeb input w) →
      (rs.map fun root => root.reg_or_slot.val).Nodup from this aligned tagNodup selected
  intro ts rs matched
  induction matched with
  | nil => simp
  | @cons web root ts rs related tail ih =>
    intro tagNodup selected
    obtain ⟨newTag, oldTags⟩ := List.nodup_cons.mp tagNodup
    refine List.nodup_cons.mpr ⟨?_, ih oldTags (fun w member => selected w (List.mem_cons_of_mem _ member))⟩
    intro duplicate
    obtain ⟨otherRoot, otherMember, sameOffset⟩ := List.mem_map.mp duplicate
    obtain ⟨otherWeb, otherTag, otherRelated⟩ := member_of_root tail _ otherMember
    have offset := (web_root_offset within frameBound (selected web List.mem_cons_self) related).1
    have otherOffset := (web_root_offset within frameBound
      (selected otherWeb (List.mem_cons_of_mem _ otherTag)) otherRelated).1
    change otherRoot.reg_or_slot.val = root.reg_or_slot.val at sameOffset
    rw [otherOffset, offset] at sameOffset
    have samePosition : input.webBase.val + 32 * otherWeb.val = input.webBase.val + 32 * web.val := by
      exact_mod_cast sameOffset
    have identical : otherWeb = web := UScalar.eq_of_val_eq (by omega)
    exact newTag (identical ▸ otherTag)

/-- Under the producer's stack layout bounds, the emitted i16 is the full
offset, and the entire root word is inside the frame. -/
theorem expected_root_offset {input : StackMapInputs} {cold : Bool} {row : RootRow}
    {root : abi.StackMapRoot} {frame : U32}
    (within : RootOffsetsFit input frame) (frameBound : frame ≤ mach.MAX_FRAME_BYTES)
    (expected : ExpectedRoot input cold row root) :
    ∃ offset : Int, root.reg_or_slot.val = offset ∧ 0 ≤ offset ∧ offset + 8 ≤ frame.val ∧
      ((∃ web : U32, lower_rt.BsWebs.of input.webs row.1 = ok web ∧
        web ≠ lower_rt.BS_WEB_NONE ∧ offset = (input.webBase.val + 32 * web.val : Nat) ∧
        offset + 32 ≤ frame.val) ∨
        ∃ value : I32, ValueRoot input cold row.1 value ∧ offset = value.val) := by
  have frameSafe : frame.val ≤ 32752 := by
    simpa [mach.MAX_FRAME_BYTES] using frameBound
  cases expected with
  | web lookup real slot =>
    obtain ⟨offset, room⟩ := web_root_offset within frameBound ⟨_, lookup, real⟩ slot
    exact ⟨_, rfl, by omega, by omega, .inl ⟨_, lookup, real, offset, room⟩⟩
  | @value offset _ _ _ selected =>
    have bounds : 0 ≤ offset.val ∧ offset.val + 8 ≤ frame.val := by
      rcases selected with spilled | ⟨reg, _, _, nonnegative, saved⟩
      · exact within.spill _ _ spilled
      · exact ⟨nonnegative, within.saved _ _ saved nonnegative⟩
    obtain ⟨nonnegative, room⟩ := bounds
    have restored : (IScalar.cast .I16 offset).val = offset.val := by
      have spec := IScalar.cast_inBounds_spec .I16 offset (by scalar_tac)
      simpa only [lift, WP.spec_ok] using spec
    exact ⟨_, restored, nonnegative, room, .inr ⟨_, selected, rfl⟩⟩

/-- Accepted maps contain exactly the roots of each input safepoint. When the
producer supplies the frame layout bounds, those offsets are exact. With
ordinary source rows, the match-state roots have distinct offsets and each
has room for the entire 32-byte state. -/
theorem map_safepoints_offsets {low : lower_rt.LowFunction} {input : StackMapInputs} {frame : U32}
    {maps : alloc.vec.Vec mach.MachSafepoint} (inFrame : RootOffsetsFit input frame)
    (run : mach.map_safepoints low input.consts input.raw input.webs input.webBase
      input.locations input.saved frame = ok (.Ok maps)) :
    List.Forall₂ (fun original emitted =>
      SafepointRoots low.ssa input original emitted ∧
      (∀ root ∈ emitted.roots.val,
        0 ≤ root.reg_or_slot.val ∧ root.reg_or_slot.val + 8 ≤ frame.val ∧
        (OrdinaryRootKinds original.roots.val →
          root.root_kind = .BinaryMatchBase → root.reg_or_slot.val + 32 ≤ frame.val)) ∧
      (OrdinaryRootKinds original.roots.val →
        ((binaryRoots emitted.roots.val).map fun root => root.reg_or_slot.val).Nodup))
      low.safepoints.val maps.val := by
  obtain ⟨aligned, limit⟩ := map_safepoints_roots run
  suffices ∀ {originals emitted}, List.Forall₂ (SafepointRoots low.ssa input) originals emitted →
      List.Forall₂ (fun original result =>
        SafepointRoots low.ssa input original result ∧
        (∀ root ∈ result.roots.val, 0 ≤ root.reg_or_slot.val ∧
          root.reg_or_slot.val + 8 ≤ frame.val ∧
          (OrdinaryRootKinds original.roots.val →
            root.root_kind = .BinaryMatchBase → root.reg_or_slot.val + 32 ≤ frame.val)) ∧
        (OrdinaryRootKinds original.roots.val →
          ((binaryRoots result.roots.val).map fun root => root.reg_or_slot.val).Nodup))
      originals emitted from this aligned
  intro originals emitted relation
  induction relation with
  | nil => exact .nil
  | cons exactRoots _ ih =>
    refine .cons ⟨exactRoots, ?_, ?_⟩ ih
    · intro root member
      obtain ⟨_, _, _, roots, _⟩ := exactRoots
      obtain ⟨row, rowMember, expected⟩ := (roots root).mp member
      obtain ⟨_, atOffset, nonnegative, room, _⟩ := expected_root_offset inFrame limit expected
      refine ⟨atOffset.symm ▸ nonnegative, atOffset.symm ▸ room, ?_⟩
      intro ordinary tagged
      cases expected with
      | web lookup real slot =>
        exact (web_root_offset inFrame limit ⟨_, lookup, real⟩ slot).2
      | value => exact (ordinary row rowMember tagged).elim
    · intro ordinary
      obtain ⟨_, _, _, _, distinct⟩ := exactRoots
      exact (distinct ordinary).unique_offsets inFrame limit


end BeamcProofs.Sim.SsaToMach.MachLowerStackMap
