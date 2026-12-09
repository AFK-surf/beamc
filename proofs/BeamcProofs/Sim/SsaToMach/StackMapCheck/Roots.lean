/-
`roots_exact`: an accepted root list is the GC-traced part of the current set, strictly
ascending, each root with the kind of its value type.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Loops

namespace BeamcProofs.Sim.SsaToMach.StackMapCheck

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- `gc_root_kind`: the root kind of a GC-traced value type. -/
def kindOf : ssa.ValType → Option beamc_core.abi.GcRootKind
  | .Term => some .TaggedTerm
  | .RawHeapPtr => some .RawHeapPtr
  | .I64 => none
  | .F64 => none
  | .Bool => none

theorem root_kind_ok_true {t : ssa.ValType} {k : beamc_core.abi.GcRootKind}
    (h : lower_rt.stackmap_check.root_kind_ok t k = ok true) : kindOf t = some k := by
  cases t <;> cases k <;> simp_all [lower_rt.stackmap_check.root_kind_ok, kindOf]

theorem kindOf_gc {t : ssa.ValType} {k} (h : kindOf t = some k) : gcType t = true := by
  cases t <;> simp_all [kindOf, gcType]

theorem gc_kindOf {t : ssa.ValType} (h : gcType t = true) : ∃ k, kindOf t = some k := by
  cases t <;> simp_all [kindOf, gcType]

abbrev Root := ssa.ValId × beamc_core.abi.GcRootKind

/-- A root accepted against the current set. -/
def GoodRoot (f : ssa.SsaFunction) (st : LC) (r : Root) : Prop :=
  ∃ h : r.1.val < f.val_types.val.length, Mem st r.1.val ∧ kindOf f.val_types.val[r.1.val] = some r.2

/-- Facts an accepted root list satisfies. -/
structure RootsExact (f : ssa.SsaFunction) (st : LC) (roots : List Root) : Prop where
  count : roots.length = st.n_gc.val
  good : ∀ r ∈ roots, GoodRoot f st r
  sorted : (roots.map (·.1.val)).Pairwise (· < ·)

private def RootsUpTo (f : ssa.SsaFunction) (st : LC) (roots : List Root) (k : Nat) : Prop :=
  (∀ j (h : j < k) (hr : j < roots.length), GoodRoot f st roots[j]) ∧
  (∀ j (h : j < k) (hr : j < roots.length) j' (hj' : j' < roots.length), j' + 1 = j →
    roots[j'].1.val < roots[j].1.val)

theorem roots_exact_spec {f : ssa.SsaFunction} {st : LC} {roots : Slice Root}
    (run : lower_rt.stackmap_check.roots_exact f st roots = ok true) :
    RootsExact f st roots.val := by
  unfold lower_rt.stackmap_check.roots_exact at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
  · rename_i sameLen
    have count : roots.val.length = st.n_gc.val := by simpa using sameLen
    unfold lower_rt.stackmap_check.roots_exact_loop at run
    have upTo : RootsUpTo f st roots.val roots.val.length := by
      refine loop_success _
        (fun (p : Bool × Usize) => p.2.val ≤ roots.val.length ∧
          (p.1 = true → RootsUpTo f st roots.val p.2.val))
        (fun r => r = true → RootsUpTo f st roots.val roots.val.length)
        ?_ ?_ _ _ ⟨Nat.zero_le _, fun _ => ⟨fun j h => by simp at h,
          fun j h => by simp at h⟩⟩ run rfl
      · rintro ⟨flag, i⟩ ⟨flag', i'⟩ ⟨bound, inv⟩ step
        dsimp only at bound inv ⊢
        simp only [lower_rt.stackmap_check.roots_exact_loop.body] at step
        split at step
        · rename_i inside
          replace inside : i.val < roots.val.length := by scalar_tac
          obtain ⟨⟨v2, kind⟩, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨insideR, atRoot⟩ := sidx_ok _ _ _ read
          obtain ⟨vi, cast, step⟩ := (bind_eq_ok _ _ _).mp step
          simp only [lift] at cast
          cases Result.ok_injective cast
          obtain ⟨ok2, flag2, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨ok3, flag3, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i3, add, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have iVal := add1_ok _ _ add
          refine ⟨by omega, fun good3 => ?_⟩
          -- `ok3 = true` forces the order check and `ok2 = true`.
          have ok2True : ok2 = true ∧ (∀ j' (hj' : j' < roots.val.length), j' + 1 = i.val →
              roots.val[j'].1.val < v2.val) := by
            split at flag3
            · rename_i pos
              obtain ⟨i4, sub, flag3⟩ := (bind_eq_ok _ _ _).mp flag3
              have subVal := usub_ok sub
              obtain ⟨⟨prev, prevKind⟩, readPrev, flag3⟩ := (bind_eq_ok _ _ _).mp flag3
              obtain ⟨insidePrev, atPrev⟩ := sidx_ok _ _ _ readPrev
              change (if prev ≥ v2 then ok false else ok ok2) = ok _ at flag3
              split at flag3
              · cases Result.ok_injective flag3; cases good3
              · rename_i lt
                cases Result.ok_injective flag3
                refine ⟨good3, fun j' hj' succ => ?_⟩
                have one : (1#usize).val = 1 := rfl
                have idx : j' = i4.val := by omega
                subst idx
                have this : roots.val[i4.val] = (prev, prevKind) := atPrev.symm
                rw [this]
                scalar_tac
            · rename_i zero
              cases Result.ok_injective flag3
              refine ⟨good3, fun j' _ succ => absurd succ ?_⟩
              have : i.val = 0 := by scalar_tac
              omega
          obtain ⟨ok2T, order⟩ := ok2True
          subst ok2T
          -- `ok2 = true` forces the range, membership and kind checks and `flag = true`.
          have good : GoodRoot f st (v2, kind) ∧ flag = true := by
            split at flag2
            · cases Result.ok_injective flag2
            · rename_i inRange
              obtain ⟨m, readMark, flag2⟩ := (bind_eq_ok _ _ _).mp flag2
              obtain ⟨insideM, rfl⟩ := vidx_ok _ _ _ readMark
              split at flag2
              · cases Result.ok_injective flag2
              · rename_i same
                obtain ⟨vt, readTy, flag2⟩ := (bind_eq_ok _ _ _).mp flag2
                obtain ⟨insideTy, rfl⟩ := vidx_ok _ _ _ readTy
                obtain ⟨b, kindOk, flag2⟩ := (bind_eq_ok _ _ _).mp flag2
                split at flag2
                · rename_i bTrue
                  cases Result.ok_injective flag2
                  subst bTrue
                  have castVal := BeamcProofs.Ssa.cast_usize v2
                  refine ⟨⟨by rw [← castVal]; exact insideTy, ?_, ?_⟩, rfl⟩
                  · unfold Mem
                    rw [← castVal, List.getElem?_eq_getElem insideM]
                    have e : ¬ (st.mark.val[(UScalar.cast .Usize v2).val] != st.tag) = true := same
                    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at e
                    rw [e]
                  · have := root_kind_ok_true kindOk
                    simp only [castVal] at this
                    exact this
                · cases Result.ok_injective flag2
          obtain ⟨goodRoot, flagT⟩ := good
          obtain ⟨prevGood, prevOrder⟩ := inv flagT
          have atI : roots.val[i.val] = (v2, kind) := atRoot.symm
          refine ⟨fun j hj hr => ?_, fun j hj hr j' hj' succ => ?_⟩
          · by_cases old : j < i.val
            · exact prevGood j old hr
            · have : j = i.val := by omega
              subst this
              rw [atI]; exact goodRoot
          · by_cases old : j < i.val
            · exact prevOrder j old hr j' hj' succ
            · have : j = i.val := by omega
              subst this
              rw [atI]; exact order j' hj' succ
        · cases Result.ok_injective step
      · rintro ⟨flag, i⟩ r ⟨bound, inv⟩ step
        dsimp only at bound inv ⊢
        simp only [lower_rt.stackmap_check.roots_exact_loop.body] at step
        split at step
        · exfalso
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          simp at step
        · rename_i outside
          cases Result.ok_injective step
          replace outside : ¬ i.val < roots.val.length := by scalar_tac
          intro good
          have : i.val = roots.val.length := by omega
          rw [← this]; exact inv good
    refine ⟨count, fun r mem => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      exact upTo.1 j hj hj
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj lt
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map]
      have le : i + 1 ≤ j := lt
      induction j, le using Nat.le_induction with
      | base => exact upTo.2 (i + 1) hj hj i hi rfl
      | succ j le ih =>
        exact lt_trans (ih (by omega) (by omega) (by omega)) (upTo.2 (j + 1) hj hj j (by omega) rfl)

/-- Accepted roots are exactly the GC-traced members, as finite sets of value ids. -/
theorem RootsExact.cover {f : ssa.SsaFunction} {st : LC} {roots : List Root}
    (inv : Inv f st) (exact : RootsExact f st roots) {v : Nat}
    (mem : Mem st v) (gc : GcVal f v) :
    ∃ r ∈ roots, r.1.val = v ∧ ∃ h : v < f.val_types.val.length, kindOf f.val_types.val[v] = some r.2 := by
  let rootIds : Finset Nat := (roots.map (·.1.val)).toFinset
  have nodup : (roots.map (·.1.val)).Nodup := exact.sorted.imp (fun h => Nat.ne_of_lt h)
  have sub : rootIds ⊆ (members st).filter (GcVal f) := by
    intro u hu
    simp only [rootIds, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨r, inRoots, rfl⟩ := hu
    obtain ⟨inside, isMem, kind⟩ := exact.good r inRoots
    exact Finset.mem_filter.2 ⟨mem_members.2 isMem, inside, kindOf_gc kind⟩
  have card : rootIds.card = ((members st).filter (GcVal f)).card := by
    rw [List.toFinset_card_of_nodup nodup, List.length_map, exact.count, inv.gc]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have : v ∈ rootIds := by
    rw [eq]; exact Finset.mem_filter.2 ⟨mem_members.2 mem, gc⟩
  simp only [rootIds, List.mem_toFinset, List.mem_map] at this
  obtain ⟨r, inRoots, rfl⟩ := this
  obtain ⟨inside, _, kind⟩ := exact.good r inRoots
  exact ⟨r, inRoots, rfl, inside, kind⟩

end BeamcProofs.Sim.SsaToMach.StackMapCheck
