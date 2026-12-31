import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
import BeamcProofs.Opt.Extracted.TcoConcrete
/-
  Program-wide closure capture lookup after replacing one function.

  `closureEntries` reads only `(captureCounts p).lookup`. A pass may drop a
  function's last `MakeFun` for an index when another function of the same
  program still builds that closure. The lowering already forces every
  `MakeFun` of one index to agree on its capture count, so the program-wide
  lookup is unchanged.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.TcoConcrete (instrMakeFun blockMakeFuns mem_of_lookup_eq_some)
open Internal

private theorem capture_lookup_none {l : List (Nat × Nat)} {k : Nat} :
    l.lookup k = none → ∀ v, (k, v) ∉ l := by
  intro h v hv
  rw [List.lookup_eq_none_iff] at h
  have := h (k, v) hv
  simp at this

private theorem mem_captureCounts {p : ssa.SsaProgram} {k v : Nat} :
    (k, v) ∈ captureCounts p ↔
      ∃ (j : Nat) (g : ssa.SsaFunction), p.functions.val[j]? = some g ∧ (k, v) ∈ g.blocks.val.flatMap blockMakeFuns := by
  unfold captureCounts
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hmem⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact ⟨j, _, List.getElem?_eq_getElem hj, hmem⟩
  · rintro ⟨j, g, hg, hmem⟩
    exact ⟨g, List.mem_of_getElem? hg, hmem⟩

/-- Two capture rows of one closure index in a lowered program agree. -/
private theorem captures_agree {p : ssa.SsaProgram} {external : Exports} {source : Program}
    (hsrc : program (funIndex := none) p external = some source) {k v w : Nat}
    (hv : (k, v) ∈ captureCounts p) (hw : (k, w) ∈ captureCounts p) : v = w := by
  obtain ⟨_, g1, hg1, hm1⟩ := mem_captureCounts.mp hv
  obtain ⟨_, g2, hg2, hm2⟩ := mem_captureCounts.mp hw
  rw [List.mem_flatMap] at hm1 hm2
  obtain ⟨b1, hb1, hm1⟩ := hm1
  obtain ⟨b2, hb2, hm2⟩ := hm2
  unfold blockMakeFuns at hm1 hm2
  rw [List.mem_filterMap] at hm1 hm2
  obtain ⟨ins1, hins1, he1⟩ := hm1
  obtain ⟨ins2, hins2, he2⟩ := hm2
  cases ins1 <;> simp [instrMakeFun] at he1
  cases ins2 <;> simp [instrMakeFun] at he2
  rename_i d1 id1 free1 d2 id2 free2
  rcases he1 with ⟨hid1, hlen1⟩
  rcases he2 with ⟨hid2, hlen2⟩
  have hidEq : id1 = id2 := UScalar.eq_of_val_eq (hid1.trans hid2.symm)
  subst hidEq
  have hcons := CoreToFullSsa.program_makeFun_consistent hsrc
    (List.mem_of_getElem? hg1) hb1 hins1 (List.mem_of_getElem? hg2) hb2 hins2
  omega

/-- Replacing function `fi` keeps every program-wide capture lookup when the new
body keeps only capture rows of the old body, and each closure index of the old
body still occurs in the new body or in another function of the program. -/
theorem captureCounts_set_lookup_eq_of_keys {p q : ssa.SsaProgram} {fi : Usize}
    {before after : ssa.SsaFunction} {external : Exports} {source : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (hqEq : q = { p with functions := p.functions.set fi after })
    (hsrc : program (funIndex := none) p external = some source)
    (hsub : ∀ k v, (k, v) ∈ after.blocks.val.flatMap blockMakeFuns →
      (k, v) ∈ before.blocks.val.flatMap blockMakeFuns)
    (hkeys : ∀ k v, (k, v) ∈ before.blocks.val.flatMap blockMakeFuns →
      (∃ m, (k, m) ∈ after.blocks.val.flatMap blockMakeFuns) ∨
      ∃ (j : Nat) (g : ssa.SsaFunction), j ≠ fi.val ∧ p.functions.val[j]? = some g ∧
        ∃ m, (k, m) ∈ g.blocks.val.flatMap blockMakeFuns) :
    ∀ idx, (captureCounts q).lookup idx = (captureCounts p).lookup idx := by
  have hlt := (List.getElem?_eq_some_iff.mp hpAt).1
  have hqSelf : q.functions.val[fi.val]? = some after := by
    rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self hlt
  have hqOther : ∀ j, j ≠ fi.val → q.functions.val[j]? = p.functions.val[j]? := by
    intro j hj; rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hqSub : ∀ k v, (k, v) ∈ captureCounts q → (k, v) ∈ captureCounts p := by
    intro k v hm
    obtain ⟨j, g, hg, hmg⟩ := mem_captureCounts.mp hm
    by_cases hj : j = fi.val
    · subst hj
      cases Option.some.inj (hqSelf.symm.trans hg)
      exact mem_captureCounts.mpr ⟨fi.val, before, hpAt, hsub k v hmg⟩
    · exact mem_captureCounts.mpr ⟨j, g, (hqOther j hj).symm.trans hg, hmg⟩
  have hqKey : ∀ k v, (k, v) ∈ captureCounts p → ∃ m, (k, m) ∈ captureCounts q := by
    intro k v hm
    obtain ⟨j, g, hg, hmg⟩ := mem_captureCounts.mp hm
    by_cases hj : j = fi.val
    · subst hj
      cases Option.some.inj (hpAt.symm.trans hg)
      rcases hkeys k v hmg with ⟨m, hm'⟩ | ⟨j', g', hj', hg', m, hm'⟩
      · exact ⟨m, mem_captureCounts.mpr ⟨fi.val, after, hqSelf, hm'⟩⟩
      · exact ⟨m, mem_captureCounts.mpr ⟨j', g', (hqOther j' hj').trans hg', hm'⟩⟩
    · exact ⟨v, mem_captureCounts.mpr ⟨j, g, (hqOther j hj).trans hg, hmg⟩⟩
  intro idx
  cases h1 : (captureCounts q).lookup idx with
  | none =>
    cases h2 : (captureCounts p).lookup idx with
    | none => rfl
    | some n2 =>
      obtain ⟨m, hm⟩ := hqKey idx n2 (mem_of_lookup_eq_some h2)
      exact absurd hm (capture_lookup_none h1 m)
  | some n1 =>
    have hm1 := hqSub idx n1 (mem_of_lookup_eq_some h1)
    cases h2 : (captureCounts p).lookup idx with
    | none => exact absurd hm1 (capture_lookup_none h2 n1)
    | some n2 => rw [captures_agree hsrc hm1 (mem_of_lookup_eq_some h2)]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
