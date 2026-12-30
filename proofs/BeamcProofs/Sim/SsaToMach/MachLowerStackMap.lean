import BeamcProofs.Sim.SsaToMach.MachLowerSafepoints
import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Sim.SsaToMach.MachLowerFrame
import BeamcProofs.Sim.SsaToMach.MachLowerInterference

namespace BeamcProofs.Sim.SsaToMach.MachLowerStackMap

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach beamc_core
open MachLowerSafepoints MachLowerFrame MachLowerInterference MachLowerLocations PhysMachRegAlloc
open MachLowerStamps (locationOf)
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok push_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

private abbrev Roots := alloc.vec.Vec abi.StackMapRoot
private abbrev RootRow := ssa.ValId × abi.GcRootKind

structure StackMapInputs where
  target : Target
  consts : Slice (Option U64)
  raw : Slice Bool
  phantom : Slice Bool
  webs : lower_rt.BsWebs
  webBase : U32
  locations : alloc.vec.Vec (Option witness.PhysLoc)
  saved : Slice I32

/-- The original stack-only root and offset statements apply when assigned
registers do not use the ABI's callee-saved register entries. -/
def StackMapInputs.noCsr (input : StackMapInputs) : Prop :=
  ∀ (index : Nat) (reg : U8), input.locations.val[index]? = some (some (witness.PhysLoc.Reg reg)) →
    mach.csr_index input.target reg = ok none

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
      (nonphantom : input.phantom.val[row.1.val]? = some false)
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
    | value sentinel _ _ _ _ => exact False.elim (real (Result.ok_injective (lookup.symm.trans sentinel)))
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
    (nonphantom : input.phantom.val[row.1.val]? = some false)
    (selected : ValueRoot input cold row.1 offset) :
    ExpectedRoot input cold row root ↔
      root = ⟨.StackSlot, row.2, IScalar.cast .I16 offset⟩ := by
  constructor
  · intro expected
    cases expected with
    | web source real _ => exact False.elim (real (Result.ok_injective (source.symm.trans lookup)))
    | value _ _ _ _ slot =>
      obtain rfl := value_root_unique slot selected
      rfl
  · rintro rfl
    exact .value lookup raw nonconstant nonphantom selected

private def RecordedWebs (base : U32) (seen : Slice Bool) (roots : Roots) : Prop :=
  ∀ web : U32, seen.val[web.val]? = some true → ∃ root ∈ roots.val, WebRoot base web root

noncomputable def binaryRoots (roots : List abi.StackMapRoot) : List abi.StackMapRoot :=
  open Classical in
  roots.filter (fun root => decide (root.root_kind = .BinaryMatchBase))

noncomputable def ordinaryRoots (roots : List abi.StackMapRoot) : List abi.StackMapRoot :=
  open Classical in
  roots.filter (fun root => !decide (root.root_kind = .BinaryMatchBase))

def OrdinaryValue (input : StackMapInputs) (cold : Bool) (row : RootRow) (root : abi.StackMapRoot) : Prop :=
  ∃ off, ValueRoot input cold row.1 off ∧ root = ⟨.StackSlot, row.2, IScalar.cast .I16 off⟩

/-- The scan emits at most one ordinary root for each contributing input row.
The retained sublist tracks multiplicities as well as membership. -/
def OrdinarySequence (input : StackMapInputs) (cold : Bool) (rows : List RootRow)
    (roots : List abi.StackMapRoot) : Prop :=
  ∃ retained : List RootRow, retained.Sublist rows ∧
    List.Forall₂ (OrdinaryValue input cold) retained (ordinaryRoots roots)

private theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {y : β} (listed : List.Forall₂ R xs ys) (entry : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction listed with
  | nil => exact .cons entry .nil
  | cons related _ ih => exact .cons related ih

private theorem forall₂_right_member {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (related : List.Forall₂ R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction related with
  | nil => simp
  | cons here _ ih =>
    intro y member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, List.mem_cons_self, here⟩
    · obtain ⟨x, found, relates⟩ := ih _ tail
      exact ⟨x, List.mem_cons_of_mem _ found, relates⟩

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
      (WebSequence input seen before → WebSequence input seen' after) ∧
      ordinaryRoots after.val = ordinaryRoots before.val := by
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
  refine ⟨?_, exactRoots, ?_, ?_⟩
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
  · cases prior
    · simp only [Bool.false_eq_true, ite_false] at appended
      obtain ⟨offset, _, emitted⟩ := appended
      rw [emitted]
      simp [ordinaryRoots, List.filter_append]
    · simp only [ite_true, eq_self] at appended
      simp [appended]

/-- A LowerRt root row that must denote a value slot: no match-context web, a boxed
value (not raw), and neither a constant nor a phantom. -/
def RowNeedsRoot (input : StackMapInputs) (row : RootRow) : Prop :=
  lower_rt.BsWebs.of input.webs row.1 = ok lower_rt.BS_WEB_NONE ∧
    input.raw.val[row.1.val]? = some false ∧ input.consts.val[row.1.val]? = some none ∧
    input.phantom.val[row.1.val]? = some false

/-- The generated table contains the value slot of the row. -/
def RowValueRooted (input : StackMapInputs) (cold : Bool) (row : RootRow)
    (roots : List abi.StackMapRoot) : Prop :=
  ∃ offset, ValueRoot input cold row.1 offset ∧ (⟨.StackSlot, row.2, IScalar.cast .I16 offset⟩ : abi.StackMapRoot) ∈ roots

private theorem record_row {input : StackMapInputs} {cold : Bool} {row : RootRow}
    {web : U32} {skipRaw phantomFlag : Bool} {constant : Option U64}
    {before intermediate after : Roots} {seen seen' : Slice Bool}
    (withoutCsr : input.noCsr)
    (recorded : RecordedWebs input.webBase seen before)
    (lookup : lower_rt.BsWebs.of input.webs row.1 = ok web)
    (matchRun : mach.record_match_root before seen input.webBase web = ok (intermediate, seen'))
    (rawRead : mach.skip_raw_root input.raw (UScalar.cast .Usize row.1) web = ok skipRaw)
    (readConst : input.consts.index_usize (UScalar.cast .Usize row.1) = ok constant)
    (readPhantom : input.phantom.index_usize (UScalar.cast .Usize row.1) = ok phantomFlag)
    (valueRun : mach.record_value_root intermediate input.target input.locations.deref input.saved
      (UScalar.cast .Usize row.1) row.2 ((core.option.Option.is_some constant || phantomFlag) || skipRaw) cold =
        ok (true, after)) :
    RecordedWebs input.webBase seen' after ∧
      (∀ root, root ∈ after.val ↔ root ∈ before.val ∨ ExpectedRoot input cold row root) ∧
      (row.2 ≠ .BinaryMatchBase → WebSequence input seen before →
        WebSequence input seen' after) ∧
      (row.2 ≠ .BinaryMatchBase →
        ordinaryRoots after.val = ordinaryRoots before.val ∨
        ∃ root, OrdinaryValue input cold row root ∧
          ordinaryRoots after.val = ordinaryRoots before.val ++ [root]) ∧
      (RowNeedsRoot input row → RowValueRooted input cold row after.val) := by
  have valueSpec := record_value_root_location
    (fun reg atReg => withoutCsr row.1.val reg (by
      simpa only [cast_usize, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using atReg))
    valueRun
  by_cases real : web ≠ lower_rt.BS_WEB_NONE
  · have rawTrue : skipRaw = true := by
      have test : (web != lower_rt.BS_WEB_NONE) = true := by
        simpa only [bne_iff_ne] using real
      apply Result.ok_injective
      simpa only [mach.skip_raw_root, ite_eq_left test] using rawRead.symm
    simp only [rawTrue, Bool.or_true, eq_self, ite_true] at valueSpec
    subst after
    obtain ⟨seenSound, exactRoots, tags, unchanged⟩ := add_web recorded ⟨row.1, lookup, real⟩ matchRun
    refine ⟨seenSound, fun root => by rw [actual_web lookup real]; exact exactRoots root,
      fun _ => tags, fun _ => .inl unchanged, ?_⟩
    rintro ⟨none, _, _, _⟩
    exact False.elim (real (Result.ok_injective (lookup.symm.trans none)))
  · have sentinel : web = lower_rt.BS_WEB_NONE := Decidable.byContradiction real
    subst web
    have matchedSpec := record_match_root_location matchRun
    rw [ite_eq_left rfl] at matchedSpec
    obtain ⟨rfl, rfl⟩ := matchedSpec
    have rawIndex : input.raw.index_usize (UScalar.cast .Usize row.1) = ok skipRaw := by
      simpa [mach.skip_raw_root] using rawRead
    obtain ⟨rawBound, atRaw⟩ := sidx_ok _ _ _ rawIndex
    obtain ⟨constBound, atConst⟩ := sidx_ok _ _ _ readConst
    obtain ⟨phantomBound, atPhantom⟩ := sidx_ok _ _ _ readPhantom
    have rawAt : input.raw.val[row.1.val]? = some skipRaw := by
      rw [← cast_usize row.1, List.getElem?_eq_getElem rawBound, ← atRaw]
    have constAt : input.consts.val[row.1.val]? = some constant := by
      rw [← cast_usize row.1, List.getElem?_eq_getElem constBound, ← atConst]
    have phantomAt : input.phantom.val[row.1.val]? = some phantomFlag := by
      rw [← cast_usize row.1, List.getElem?_eq_getElem phantomBound, ← atPhantom]
    by_cases ignored : ((core.option.Option.is_some constant || phantomFlag) || skipRaw) = true
    · rw [ite_eq_left ignored] at valueSpec
      subst after
      refine ⟨recorded, (fun root => ⟨Or.inl, fun h => h.elim id ?_⟩), fun _ => id, fun _ => .inl rfl, ?_⟩
      swap
      · rintro ⟨_, used, nonconstant, nonphantom⟩
        have rawFalse := Option.some.inj (rawAt.symm.trans used)
        have absent := Option.some.inj (constAt.symm.trans nonconstant)
        have notPhantom := Option.some.inj (phantomAt.symm.trans nonphantom)
        simp [rawFalse, absent, notPhantom, core.option.Option.is_some] at ignored
      intro expected
      cases expected with
      | web atWeb real _ => exact False.elim (real (Result.ok_injective (atWeb.symm.trans lookup)))
      | value _ used nonconstant nonphantom _ =>
        have rawFalse := Option.some.inj (rawAt.symm.trans used)
        have absent := Option.some.inj (constAt.symm.trans nonconstant)
        have notPhantom := Option.some.inj (phantomAt.symm.trans nonphantom)
        simp [rawFalse, absent, notPhantom, core.option.Option.is_some] at ignored
    · rw [ite_eq_right ignored] at valueSpec
      have flags := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true ignored)
      have constPhantom := Bool.or_eq_false_iff.mp flags.1
      have absent : constant = none := by cases constant <;>
        simp_all [core.option.Option.is_some]
      obtain ⟨offset, appended, selected⟩ := valueSpec
      have actual : ValueRoot input cold row.1 offset := by
        simpa only [ValueRoot, cast_usize, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using selected
      have expected (root : abi.StackMapRoot) := actual_value (root := root) lookup (rawAt.trans (congrArg some flags.2))
        (constAt.trans (congrArg some absent)) (phantomAt.trans (congrArg some constPhantom.2)) actual
      refine ⟨?_, fun root => by rw [appended, List.mem_append, List.mem_singleton, expected root], ?_, ?_,
        fun _ => ⟨offset, actual, by rw [appended]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩⟩
      · intro web marked
        obtain ⟨root, mem, slot⟩ := recorded web marked
        rw [appended]
        exact ⟨root, List.mem_append_left _ mem, slot⟩
      · rintro ordinary ⟨tags, distinct, marked, aligned⟩
        refine ⟨tags, distinct, marked, ?_⟩
        rw [appended]
        simpa [binaryRoots, List.filter_append, ordinary] using aligned
      · intro ordinary
        let entry : abi.StackMapRoot := ⟨.StackSlot, row.2, IScalar.cast .I16 offset⟩
        refine .inr ⟨entry, ⟨offset, actual, rfl⟩, ?_⟩
        rw [appended]
        simp [ordinaryRoots, List.filter_append, entry, ordinary]

private theorem reset_web_seen {before after : alloc.vec.Vec Bool}
    (run : mach.map_safepoints_loop0_loop4 before 0#usize = ok after) :
    ∀ i : Nat, after.val[i]? ≠ some true := by
  unfold mach.map_safepoints_loop0_loop4 at run
  refine loop_success _
    (fun (seen, k) => ∀ i < k.val, seen.val[i]? ≠ some true)
    (fun seen => ∀ i : Nat, seen.val[i]? ≠ some true)
    ?_ ?_ _ _ (by simp) run
  · rintro ⟨seen, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.map_safepoints_loop0_loop4.body] at step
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
    simp only [mach.map_safepoints_loop0_loop4.body] at step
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
    (withoutCsr : input.noCsr)
    (clear : ∀ i : Nat, before.val[i]? ≠ some true)
    (run : mach.map_safepoints_loop0_loop5 input.target input.consts input.raw input.phantom input.webs.web input.webs.count
      input.webBase input.locations input.saved flag before rows cold
      (alloc.vec.Vec.with_capacity _ rows.len) 0#usize = ok (true, after, roots)) :
    flag = true ∧ RootPrefix input cold rows.val roots ∧
      (OrdinaryRootKinds rows.val → DistinctWebRoots input roots.val ∧
        OrdinarySequence input cold rows.val roots.val) ∧
      (∀ row ∈ rows.val, RowNeedsRoot input row → RowValueRooted input cold row roots.val) := by
  unfold mach.map_safepoints_loop0_loop5 at run
  refine loop_success _
    (fun (okFlag, seen, roots, k) => okFlag = true → flag = true ∧
      RecordedWebs input.webBase seen.slice roots ∧ RootPrefix input cold (rows.val.take k.val) roots ∧
      (OrdinaryRootKinds rows.val → WebSequence input seen.slice roots ∧
        OrdinarySequence input cold (rows.val.take k.val) roots.val) ∧
      (∀ row ∈ rows.val.take k.val, RowNeedsRoot input row → RowValueRooted input cold row roots.val))
    (fun (okFlag, _, roots) => okFlag = true → flag = true ∧ RootPrefix input cold rows.val roots ∧
      (OrdinaryRootKinds rows.val → DistinctWebRoots input roots.val ∧
        OrdinarySequence input cold rows.val roots.val) ∧
      (∀ row ∈ rows.val, RowNeedsRoot input row → RowValueRooted input cold row roots.val))
    ?_ ?_ _ _ ?_ run rfl
  · rintro ⟨okFlag, seen, roots, k⟩ ⟨needed, seen', roots', nextIndex⟩ invariant step
    simp only [mach.map_safepoints_loop0_loop5.body, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
    split at step
    · obtain ⟨⟨id, kind⟩, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨web, lookup, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨intermediate, outputSeen⟩, matchRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨raw, rawRead, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨constant, readConst, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨phantomFlag, readPhantom, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨accepted, valueRoots⟩, valueRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change (okFlag && accepted) = true at good
      obtain ⟨oldOk, newOk⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨started, recorded, exactBefore, tags, rooted⟩ := invariant oldOk
      obtain ⟨inside, atRow⟩ := vidx_ok _ _ _ selected
      subst accepted
      have webLookup : lower_rt.BsWebs.of input.webs id = ok web := by
        exact (webs_eta input.webs) ▸ lookup
      obtain ⟨recorded', appended, tags', values, newRooted⟩ := record_row (row := (id, kind)) withoutCsr
        recorded webLookup matchRun rawRead readConst readPhantom valueRun
      refine ⟨started, recorded', ?_, ?_, ?_⟩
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
        have ordinaryKind : (id, kind).2 ≠ .BinaryMatchBase := by
          apply ordinary
          rw [atRow]
          exact List.getElem_mem inside
        obtain ⟨oldTags, ⟨retained, sublist, related⟩⟩ := tags ordinary
        refine ⟨tags' ordinaryKind oldTags, ?_⟩
        rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← atRow]
        rcases values ordinaryKind with same | ⟨root, expected, last⟩
        · exact ⟨retained, sublist.trans (List.sublist_append_left _ _), same.symm ▸ related⟩
        · exact ⟨retained ++ [(id, kind)], sublist.append (List.Sublist.refl _),
            last.symm ▸ forall₂_snoc related expected⟩
      · intro row member needs
        rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← atRow] at member
        rcases List.mem_append.mp member with old | fresh
        · obtain ⟨offset, slot, present⟩ := rooted row old needs
          exact ⟨offset, slot, ((appended _).mpr (.inl present))⟩
        · rw [List.mem_singleton] at fresh
          subst fresh
          exact newRooted needs
    · cases Result.ok_injective step
  · rintro ⟨okFlag, seen, roots, k⟩ ⟨flag', finalSeen, finalRoots⟩ invariant step
    simp only [mach.map_safepoints_loop0_loop5.body, lift, bind_ok, alloc.vec.Vec.deref_mut] at step
    split at step
    · iterate 8
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      change ¬ k.val < rows.val.length at outside
      intro good
      obtain ⟨started, _, correct, tags, rooted⟩ := invariant good
      refine ⟨started, by simpa only [List.take_of_length_le (le_of_not_gt outside)] using correct, ?_,
        by simpa only [List.take_of_length_le (le_of_not_gt outside)] using rooted⟩
      intro ordinary
      obtain ⟨⟨tags, distinct, tagged, aligned⟩, sequence⟩ := tags ordinary
      exact ⟨⟨tags, distinct, fun w member => (tagged w member).2, aligned⟩,
        by simpa only [List.take_of_length_le (le_of_not_gt outside)] using sequence⟩
  · intro good
    refine ⟨good, ?_, ?_, ?_, ?_⟩
    · intro web seen
      exact False.elim (clear web.val seen)
    · intro root
      simp [alloc.vec.Vec.with_capacity]
    · intro _
      exact ⟨⟨[], List.nodup_nil, by simp, .nil⟩, ⟨[], .slnil, .nil⟩⟩
    · intro row member
      simp at member

/-- A generated table entry is tied to its actual cold-path decision and
contains exactly the roots selected by the LowerRt rows at that safepoint. -/
def SafepointRoots (f : ssa.SsaFunction) (input : StackMapInputs) (source : lower_rt.Safepoint)
    (target : mach.MachSafepoint) : Prop :=
  source.line = target.line ∧
    ∃ cold, mach.is_cold_safepoint f input.consts input.webs
      (UScalar.cast .Usize source.block) (UScalar.cast .Usize source.instr) = ok cold ∧
      RootPrefix input cold source.roots.val target.roots ∧
      (OrdinaryRootKinds source.roots.val → DistinctWebRoots input target.roots.val ∧
        OrdinarySequence input cold source.roots.val target.roots.val) ∧
      (∀ row ∈ source.roots.val, RowNeedsRoot input row → RowValueRooted input cold row target.roots.val)

private theorem scan_safepoints {input : StackMapInputs} {f : ssa.SsaFunction}
    {points : alloc.vec.Vec lower_rt.Safepoint} {seen : alloc.vec.Vec Bool}
    {maps : alloc.vec.Vec mach.MachSafepoint}
    (withoutCsr : input.noCsr)
    (run : mach.map_safepoints_loop0 points input.target input.consts input.raw input.phantom input.webs.web
      input.webs.count input.webBase input.locations input.saved 0#u8 false f
      (alloc.vec.Vec.with_capacity _ points.len) 0#usize true seen = ok (maps, true)) :
    List.Forall₂ (SafepointRoots f input) points.val maps.val := by
  unfold mach.map_safepoints_loop0 at run
  refine loop_success _
    (fun (out, k, flag, _) => flag = true →
      List.Forall₂ (SafepointRoots f input) (points.val.take k.val) out.val)
    (fun (out, flag) => flag = true → List.Forall₂ (SafepointRoots f input) points.val out.val)
    ?_ ?_ _ _ (by simp [alloc.vec.Vec.with_capacity]) run rfl
  · rintro ⟨out, k, okFlag, seen⟩ ⟨next, nextIndex, flag, nextSeen⟩ invariant step
    simp only [mach.map_safepoints_loop0.body, lift, bind_ok, Bool.false_eq_true, ite_false] at step
    split at step
    · obtain ⟨point, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cold, classified, step⟩ := (bind_eq_ok _ _ _).mp step
      have emptyRoots : mach.safepoint_roots point.roots.len 0#u8 =
          ok (alloc.vec.Vec.with_capacity _ point.roots.len) := rfl
      rw [emptyRoots, bind_ok] at step
      obtain ⟨cleared, reset, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨accepted, _, roots⟩, computed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, written, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change flag = true at good
      subst flag
      obtain ⟨priorOk, rootsExact, rootTags, rowsRooted⟩ := scan_roots withoutCsr (reset_web_seen reset) computed
      obtain ⟨inside, selected⟩ := vidx_ok _ _ _ atIndex
      have coldRun : mach.is_cold_safepoint f input.consts input.webs
          (UScalar.cast .Usize point.block) (UScalar.cast .Usize point.instr) = ok cold := by
        exact (webs_eta input.webs) ▸ classified
      change List.Forall₂ (SafepointRoots f input) (points.val.take nextIndex.val) next.val
      rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← selected, push_ok _ _ _ written]
      exact forall₂_snoc (invariant priorOk) ⟨rfl, cold, coldRun, rootsExact, rootTags, rowsRooted⟩
    · cases Result.ok_injective step
  · rintro ⟨out, k, okFlag, seen⟩ ⟨maps, flag⟩ invariant step
    simp only [mach.map_safepoints_loop0.body, lift, bind_ok, Bool.false_eq_true, ite_false] at step
    split at step
    · iterate 7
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
    (withoutCsr : input.noCsr)
    (run : mach.map_safepoints low input.target input.consts input.raw input.phantom input.webs input.webBase
      input.locations input.saved frame 0#u8 false = ok (.Ok maps)) :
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
      exact ⟨scan_safepoints withoutCsr (accepted ▸ mapped), le_of_not_gt bounded⟩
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

/-- The stack-map input uses the selector's physical frame decomposition. -/
structure StackMapFrame (input : StackMapInputs) (layout : MachFrameLayout) (frame : U32) : Prop where
  saves : RegisterSaveArea layout input.saved
  webBase : input.webBase.val = layout.webBase
  webCount : input.webs.count.val = layout.webCount
  total : layout.totalFrame = frame.val
  index : ∀ id web, lower_rt.BsWebs.of input.webs id = ok web →
    web ≠ lower_rt.BS_WEB_NONE → web.val < input.webs.count.val

theorem StackMapFrame.offsetsFit {input : StackMapInputs} {layout : MachFrameLayout}
    {frame spill : U32} (placement : StackMapFrame input layout frame)
    {types : alloc.vec.Vec ssa.ValType} {t : Target}
    (accepted : LocationsOK t spill types input.locations) (spillFits : spill.val ≤ layout.spillBytes) :
    RootOffsetsFit input frame := by
  have total := layout.fits
  have inside : layout.webBase + 32 * layout.webCount ≤ frame.val := by
    rw [← placement.total]
    simpa only [MachFrameLayout.webBase, MachFrameLayout.stackBase] using total
  have spillEnd : layout.spillBytes ≤ frame.val := by
    simp only [MachFrameLayout.webBase, MachFrameLayout.stackBase] at inside
    omega
  have stackEnd : layout.stackBase ≤ frame.val := by
    simp only [MachFrameLayout.webBase] at inside
    omega
  refine ⟨?_, ?_, by simpa only [placement.webBase, placement.webCount] using inside, placement.index⟩
  · intro id off atOff
    obtain ⟨_, _, valid⟩ := accepted id.val _ atOff
    simp only [MachLocOK] at valid
    omega
  · intro i off lookup nonnegative
    have fits := (placement.saves.fits i off lookup nonnegative).2.1
    omega

private theorem value_frame_offset {input : StackMapInputs} {cold : Bool} {id : ssa.ValId}
    {frame : U32} {off : I32} (within : RootOffsetsFit input frame)
    (frameBound : frame ≤ mach.MAX_FRAME_BYTES) (value : ValueRoot input cold id off) :
    (IScalar.cast .I16 off).val = off.val ∧ 0 ≤ off.val ∧ off.val + 8 ≤ frame.val := by
  have frameSafe : frame.val ≤ 32752 := by simpa [mach.MAX_FRAME_BYTES] using frameBound
  have bounds : 0 ≤ off.val ∧ off.val + 8 ≤ frame.val := by
    rcases value with spilled | ⟨reg, _, _, nonnegative, saved⟩
    · exact within.spill _ _ spilled
    · exact ⟨nonnegative, within.saved _ _ saved nonnegative⟩
  obtain ⟨nonnegative, room⟩ := bounds
  have restored : (IScalar.cast .I16 off).val = off.val := by
    have spec := IScalar.cast_inBounds_spec .I16 off (by scalar_tac)
    simpa only [lift, WP.spec_ok] using spec
  exact ⟨restored, nonnegative, room⟩

private theorem ordinary_below_web {input : StackMapInputs} {layout : MachFrameLayout}
    {frame spill : U32} (placement : StackMapFrame input layout frame)
    {types : alloc.vec.Vec ssa.ValType} {t : Target}
    (accepted : LocationsOK t spill types input.locations) (spillFits : spill.val ≤ layout.spillBytes)
    {cold : Bool} {id : ssa.ValId} {off : I32} (value : ValueRoot input cold id off) :
    off.val + 8 ≤ layout.webBase := by
  rcases value with spilled | ⟨reg, _, _, nonnegative, saved⟩
  · obtain ⟨_, _, valid⟩ := accepted id.val _ spilled
    have inSpill := spill_disjoint_stackAlloc spillFits valid
    simp only [MachLocOK] at valid
    simp only [MachFrameLayout.webBase]
    omega
  · have inSave := (placement.saves.fits _ off saved nonnegative).2.1
    simp only [MachFrameLayout.webBase]
    omega

private theorem ordinary_separate {input : StackMapInputs} {layout : MachFrameLayout}
    {frame spill : U32} (placement : StackMapFrame input layout frame)
    {types : alloc.vec.Vec ssa.ValType} {t : Target}
    (accepted : LocationsOK t spill types input.locations) (spillFits : spill.val ≤ layout.spillBytes)
    {cold : Bool} {a b : ssa.ValId} {offA offB : I32} (first : ValueRoot input cold a offA)
    (second : ValueRoot input cold b offB) (different : locationOf input.locations a ≠ locationOf input.locations b) :
    offA.val ≠ offB.val := by
  intro same
  obtain rfl : offB = offA := IScalar.eq_of_val_eq same.symm
  rcases first with spilled | ⟨reg, placed, _, nonnegative, saved⟩ <;>
    rcases second with otherSpilled | ⟨otherReg, otherPlaced, _, otherNonnegative, otherSaved⟩
  · apply different
    simp [locationOf, spilled, otherSpilled]
  · obtain ⟨_, _, valid⟩ := accepted a.val _ spilled
    have fit := spill_disjoint_saveArea spillFits valid
    have savedAfter := (placement.saves.fits _ _ otherSaved otherNonnegative).1
    omega
  · obtain ⟨_, _, valid⟩ := accepted b.val _ otherSpilled
    have fit := spill_disjoint_saveArea spillFits valid
    have savedAfter := (placement.saves.fits _ _ saved nonnegative).1
    omega
  · obtain ⟨_, _, valid⟩ := accepted a.val _ placed
    obtain ⟨_, _, otherValid⟩ := accepted b.val _ otherPlaced
    rw [saved_register_index (machLocOK_reg_lt_64 valid)] at saved
    rw [saved_register_index (machLocOK_reg_lt_64 otherValid)] at otherSaved
    have sameReg := UScalar.eq_of_val_eq (placement.saves.unique _ _ _ saved otherSaved nonnegative)
    apply different
    simp [locationOf, placed, otherPlaced, sameReg]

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
    obtain ⟨otherWeb, otherTag, otherRelated⟩ := forall₂_right_member tail _ otherMember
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
  cases expected with
  | web lookup real slot =>
    obtain ⟨offset, room⟩ := web_root_offset within frameBound ⟨_, lookup, real⟩ slot
    exact ⟨_, rfl, by omega, by omega, .inl ⟨_, lookup, real, offset, room⟩⟩
  | @value offset _ _ _ _ selected =>
    obtain ⟨restored, nonnegative, room⟩ := value_frame_offset within frameBound selected
    exact ⟨_, restored, nonnegative, room, .inr ⟨_, selected, rfl⟩⟩

/-- Accepted maps contain exactly the roots of each input safepoint. When the
producer supplies the frame layout bounds, those offsets are exact. With
ordinary source rows, the match-state roots have distinct offsets and each
has room for the entire 32-byte state. -/
theorem map_safepoints_offsets {low : lower_rt.LowFunction} {input : StackMapInputs} {frame : U32}
    {maps : alloc.vec.Vec mach.MachSafepoint} (inFrame : RootOffsetsFit input frame)
    (withoutCsr : input.noCsr)
    (run : mach.map_safepoints low input.target input.consts input.raw input.phantom input.webs input.webBase
      input.locations input.saved frame 0#u8 false = ok (.Ok maps)) :
    List.Forall₂ (fun original emitted =>
      SafepointRoots low.ssa input original emitted ∧
      (∀ root ∈ emitted.roots.val,
        0 ≤ root.reg_or_slot.val ∧ root.reg_or_slot.val + 8 ≤ frame.val ∧
        (OrdinaryRootKinds original.roots.val →
          root.root_kind = .BinaryMatchBase → root.reg_or_slot.val + 32 ≤ frame.val)) ∧
      (OrdinaryRootKinds original.roots.val →
        ((binaryRoots emitted.roots.val).map fun root => root.reg_or_slot.val).Nodup))
      low.safepoints.val maps.val := by
  obtain ⟨aligned, limit⟩ := map_safepoints_roots withoutCsr run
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
      obtain ⟨_, _, _, _, distinct, _⟩ := exactRoots
      exact (distinct ordinary).1.unique_offsets inFrame limit


private theorem ordinary_offsets_nodup {input : StackMapInputs} {layout : MachFrameLayout}
    {frame spill : U32} (placement : StackMapFrame input layout frame)
    {types : alloc.vec.Vec ssa.ValType} {t : Target}
    (accepted : LocationsOK t spill types input.locations) (spillFits : spill.val ≤ layout.spillBytes)
    (frameBound : frame ≤ mach.MAX_FRAME_BYTES)
    {cold : Bool} {rows : List RootRow} {roots : List abi.StackMapRoot}
    (independent : Noninterfering input.locations (rows.map Prod.fst))
    (sequence : OrdinarySequence input cold rows roots) :
    ((ordinaryRoots roots).map fun root => root.reg_or_slot.val).Nodup := by
  obtain ⟨retained, keeps, aligned⟩ := sequence
  have separated : rows.Pairwise (fun a b => locationOf input.locations a.1 ≠ locationOf input.locations b.1) := by
    simpa only [List.pairwise_map] using independent.2
  have bounded := placement.offsetsFit accepted spillFits
  suffices ∀ {rs : List RootRow} {vs : List abi.StackMapRoot},
      List.Forall₂ (OrdinaryValue input cold) rs vs →
      rs.Pairwise (fun a b => locationOf input.locations a.1 ≠ locationOf input.locations b.1) →
      (vs.map fun root => root.reg_or_slot.val).Nodup from this aligned (separated.sublist keeps)
  intro rs vs matched
  induction matched with
  | nil => simp
  | @cons row root rs vs related tail ih =>
    intro distinct
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp distinct
    refine List.nodup_cons.mpr ⟨?_, ih rest⟩
    intro duplicate
    obtain ⟨other, member, same⟩ := List.mem_map.mp duplicate
    obtain ⟨prior, retained, expected⟩ := forall₂_right_member tail _ member
    obtain ⟨off, selected, rfl⟩ := related
    obtain ⟨otherOff, otherSelected, rfl⟩ := expected
    have noAlias := ordinary_separate placement accepted spillFits otherSelected selected
      (Ne.symm (head prior retained))
    apply noAlias
    have first := (value_frame_offset bounded frameBound otherSelected).1
    have second := (value_frame_offset bounded frameBound selected).1
    change (IScalar.cast .I16 otherOff).val = (IScalar.cast .I16 off).val at same
    rwa [first, second] at same

private theorem nodup_map_complement {α β : Type} (test : α → Bool) (label : α → β)
    {rows : List α}
    (yes : ((rows.filter test).map label).Nodup)
    (no : ((rows.filter fun r => !(test r)).map label).Nodup)
    (separate : ∀ a ∈ rows.filter test, ∀ b ∈ rows.filter (fun r => !(test r)), label a ≠ label b) :
    (rows.map label).Nodup := by
  induction rows with
  | nil => simp
  | cons item rest ih =>
    have tailSeparate : ∀ a ∈ rest.filter test, ∀ b ∈ rest.filter (fun r => !(test r)), label a ≠ label b := by
      intro a ha b hb
      apply separate a (List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩) b
      exact List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩
    cases selected : test item
    · have here : item ∈ (item :: rest).filter (fun r => !(test r)) := by simp [selected]
      simp only [List.filter_cons, selected, Bool.false_eq_true, ite_false] at yes
      simp only [List.filter_cons, selected, Bool.not_false, ite_true, List.map_cons,
        List.nodup_cons] at no
      refine List.nodup_cons.mpr ⟨?_, ih yes no.2 tailSeparate⟩
      intro duplicate
      obtain ⟨other, member, same⟩ := List.mem_map.mp duplicate
      cases tagged : test other
      · exact no.1 (List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨member, by simp [tagged]⟩, same⟩)
      · exact (separate other (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ member, tagged⟩) item here) same
    · have here : item ∈ (item :: rest).filter test := by simp [selected]
      simp only [List.filter_cons, selected, Bool.not_true, Bool.false_eq_true, ite_false] at no
      simp only [List.filter_cons, selected, ite_true, List.map_cons, List.nodup_cons] at yes
      refine List.nodup_cons.mpr ⟨?_, ih yes.2 no tailSeparate⟩
      intro duplicate
      obtain ⟨other, member, same⟩ := List.mem_map.mp duplicate
      cases tagged : test other
      · exact (separate item here other
          (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ member, by simp [tagged]⟩)) same.symm
      · exact yes.1 (List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨member, tagged⟩, same⟩)

/-- A stack-map root set occupies distinct frame words. Every ordinary
root word also ends before every 32-byte match-state region in the row. -/
theorem safepoint_regions_and_nodup {f : ssa.SsaFunction}
    {input : StackMapInputs} {layout : MachFrameLayout} {frame spill : U32}
    (placement : StackMapFrame input layout frame)
    {types : alloc.vec.Vec ssa.ValType} {t : Target}
    (accepted : LocationsOK t spill types input.locations) (spillFits : spill.val ≤ layout.spillBytes)
    (frameBound : frame ≤ mach.MAX_FRAME_BYTES)
    {source : lower_rt.Safepoint} {target : mach.MachSafepoint}
    (roots : SafepointRoots f input source target)
    (ordinary : OrdinaryRootKinds source.roots.val)
    (noninterfering : Noninterfering input.locations (source.roots.val.map Prod.fst)) :
    (∀ plain ∈ ordinaryRoots target.roots.val, ∀ web ∈ binaryRoots target.roots.val,
       plain.reg_or_slot.val + 8 ≤ web.reg_or_slot.val) ∧
    ((ordinaryRoots target.roots.val).map fun r => r.reg_or_slot.val).Nodup ∧
    (target.roots.val.map fun r => r.reg_or_slot.val).Nodup := by
  obtain ⟨_, cold, _, _, described, _⟩ := roots
  obtain ⟨uniqueWebs, values⟩ := described ordinary
  have within := placement.offsetsFit accepted spillFits
  have bounds : ∀ plain ∈ ordinaryRoots target.roots.val, ∀ web ∈ binaryRoots target.roots.val,
      plain.reg_or_slot.val + 8 ≤ web.reg_or_slot.val := by
    intro plain atPlain web atWeb
    obtain ⟨_, _, values⟩ := values
    obtain ⟨_, _, ⟨off, chosen, rfl⟩⟩ := forall₂_right_member values plain atPlain
    obtain ⟨_, _, selected, align⟩ := uniqueWebs
    obtain ⟨tag, member, webRoot⟩ := forall₂_right_member align web atWeb
    have exactWeb := (web_root_offset within frameBound (selected tag member) webRoot).1
    have room := ordinary_below_web placement accepted spillFits chosen
    have exactPlain := (value_frame_offset within frameBound chosen).1
    change (IScalar.cast .I16 off).val + 8 ≤ web.reg_or_slot.val
    rw [exactPlain, exactWeb, placement.webBase]
    omega
  have valuesUnique := ordinary_offsets_nodup placement accepted spillFits frameBound noninterfering values
  have websUnique := uniqueWebs.unique_offsets within frameBound
  refine ⟨bounds, valuesUnique, ?_⟩
  open Classical in
  apply nodup_map_complement (fun r => decide (r.root_kind = .BinaryMatchBase)) _ websUnique valuesUnique
  intro web atWeb value atValue
  have separate := bounds value atValue web atWeb
  omega

/-- The production mapper's accepted table inherits the per-safepoint frame
separation and uniqueness facts. The LowerRt source rows at each point are
ordinary and use pairwise distinct simultaneously live physical locations. -/
theorem map_safepoints_frame_regions {low : lower_rt.LowFunction}
    {input : StackMapInputs} {layout : MachFrameLayout} {frame spill : U32}
    (placement : StackMapFrame input layout frame)
    {t : Target} (accepted : LocationsOK t spill low.ssa.val_types input.locations)
    (spillFits : spill.val ≤ layout.spillBytes)
    (source : ∀ point ∈ low.safepoints.val, OrdinaryRootKinds point.roots.val ∧
      Noninterfering input.locations (point.roots.val.map Prod.fst))
    {maps : alloc.vec.Vec mach.MachSafepoint}
    (withoutCsr : input.noCsr)
    (run : mach.map_safepoints low input.target input.consts input.raw input.phantom input.webs input.webBase
      input.locations input.saved frame 0#u8 false = ok (.Ok maps)) :
    List.Forall₂ (fun before after => SafepointRoots low.ssa input before after ∧
      (∀ plain ∈ ordinaryRoots after.roots.val, ∀ web ∈ binaryRoots after.roots.val,
       plain.reg_or_slot.val + 8 ≤ web.reg_or_slot.val) ∧
      ((ordinaryRoots after.roots.val).map fun root => root.reg_or_slot.val).Nodup ∧
      (after.roots.val.map fun root => root.reg_or_slot.val).Nodup)
      low.safepoints.val maps.val := by
  obtain ⟨related, frameBound⟩ := map_safepoints_roots withoutCsr run
  suffices ∀ {xs ys}, List.Forall₂ (SafepointRoots low.ssa input) xs ys →
      (∀ point ∈ xs, OrdinaryRootKinds point.roots.val ∧
        Noninterfering input.locations (point.roots.val.map Prod.fst)) →
      List.Forall₂ (fun before after => SafepointRoots low.ssa input before after ∧
        (∀ plain ∈ ordinaryRoots after.roots.val, ∀ web ∈ binaryRoots after.roots.val,
         plain.reg_or_slot.val + 8 ≤ web.reg_or_slot.val) ∧
        ((ordinaryRoots after.roots.val).map fun root => root.reg_or_slot.val).Nodup ∧
        (after.roots.val.map fun root => root.reg_or_slot.val).Nodup) xs ys from this related source
  intro xs ys paired
  induction paired with
  | nil => exact fun _ => .nil
  | cons matched _ ih =>
    intro valid
    obtain ⟨ordinary, independent⟩ := valid _ List.mem_cons_self
    exact .cons ⟨matched, safepoint_regions_and_nodup placement accepted spillFits frameBound matched
      ordinary independent⟩ (ih fun point member => valid point (List.mem_cons_of_mem _ member))

/-- Every LowerRt root row that must denote a value (boxed, no web, not constant, not phantom)
has its value slot in the generated table: `map_safepoints` fails rather than drop such a
root (`record_value_root` rejects a register without a cold save slot or a missing location). -/
theorem map_safepoints_rows_rooted {low : lower_rt.LowFunction} {input : StackMapInputs} {frame : U32}
    {maps : alloc.vec.Vec mach.MachSafepoint}
    (withoutCsr : input.noCsr)
    (run : mach.map_safepoints low input.target input.consts input.raw input.phantom input.webs input.webBase
      input.locations input.saved frame 0#u8 false = ok (.Ok maps)) :
    List.Forall₂ (fun source target => ∃ cold,
      mach.is_cold_safepoint low.ssa input.consts input.webs
        (UScalar.cast .Usize source.block) (UScalar.cast .Usize source.instr) = ok cold ∧
      ∀ row ∈ source.roots.val, RowNeedsRoot input row → RowValueRooted input cold row target.roots.val)
      low.safepoints.val maps.val :=
  List.Forall₂.imp (fun _ _ ⟨_, cold, classified, _, _, rooted⟩ => ⟨cold, classified, rooted⟩)
    (map_safepoints_roots withoutCsr run).1

end BeamcProofs.Sim.SsaToMach.MachLowerStackMap
