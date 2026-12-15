/-
L1 (stage 101, Route B): a block's rows in `f` (`old`), in the split function (`new`) and in the
padded function (`pad`) side by side, with the list of split sites.

A site is a wide instruction `i` of `old` whose checked chunk starts at row `k` of `new` (and of
`pad`, where it is `padOf i`). Every other row is the same instruction of `old` in all three.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWidePad

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open Outer Pad

/-- A split site: the chunk of wide instruction `i` starts at row `k`. -/
structure Site where
  k : Nat
  i : ssa.SsaInstr
  chunk : alloc.vec.Vec ssa.SsaInstr
  n0 : Usize
  types : alloc.vec.Vec ssa.ValType

def Site.len (s : Site) : Nat := s.chunk.val.length

inductive Tri (V : List ssa.ValType) (t0 : Nat) :
    List ssa.SsaInstr → List ssa.SsaInstr → List ssa.SsaInstr → Nat → List Site → Prop
  | nil : Tri V t0 [] [] [] t0 []
  | keep {old new pad : List ssa.SsaInstr} {t : Nat} {sites : List Site} (i : ssa.SsaInstr) :
      Tri V t0 old new pad t sites → Tri V t0 (old ++ [i]) (new ++ [i]) (pad ++ [i]) t sites
  | split {old new pad : List ssa.SsaInstr} {t : Nat} {sites : List Site} (i : ssa.SsaInstr)
      (chunk : alloc.vec.Vec ssa.SsaInstr) (types : alloc.vec.Vec ssa.ValType) (n0 : Usize) :
      Tri V t0 old new pad t sites → n0.val = t → t ≤ types.val.length → types.val <+: V →
      lower_rt.split_chunks_ok i (alloc.vec.Vec.deref chunk) n0 (alloc.vec.Vec.deref types) = ok true →
      Tri V t0 (old ++ [i]) (new ++ chunk.val) (pad ++ padOf i chunk.val.length) types.val.length
        (sites ++ [⟨new.length, i, chunk, n0, types⟩])

theorem _root_.BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Outer.SplitRows.tri {V : List ssa.ValType}
    {t0 t : Nat} {old new : List ssa.SsaInstr} (r : SplitRows V t0 old new t) :
    ∃ pad sites, Tri V t0 old new pad t sites := by
  induction r with
  | nil => exact ⟨[], [], .nil⟩
  | keep i _ ih =>
    obtain ⟨pad, sites, h⟩ := ih
    exact ⟨_, _, .keep i h⟩
  | split i chunk types n0 _ e1 e2 e3 ok ih =>
    obtain ⟨pad, sites, h⟩ := ih
    exact ⟨_, _, .split i chunk types n0 h e1 e2 e3 ok⟩

theorem Tri.padRows {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : PadRows old new pad := by
  induction r with
  | nil => exact .nil
  | keep i _ ih => exact .keep i ih
  | split i chunk types n0 _ _ _ _ ok ih =>
    exact .split i chunk.val ih (by simpa using Check.split_chunks_ok_pos ok)

theorem Tri.length {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : pad.length = new.length :=
  r.padRows.length

theorem Tri.t0_le {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : t0 ≤ t := by
  induction r with
  | nil => exact Nat.le_refl _
  | keep _ _ ih => exact ih
  | split _ _ _ _ _ e1 e2 _ _ ih => omega

/-- What a site gives. -/
structure SiteOk (V : List ssa.ValType) (t0 : Nat) (old new pad : List ssa.SsaInstr) (s : Site) : Prop where
  pos : 0 < s.len
  fits : s.k + s.len ≤ new.length
  newAt : ∀ j (h : j < s.len), new[s.k + j]? = some (s.chunk.val[j]'h)
  padAt : ∀ j < s.len, pad[s.k + j]? = (padOf s.i s.len)[j]?
  orig : s.i ∈ old
  ok : lower_rt.split_chunks_ok s.i (alloc.vec.Vec.deref s.chunk) s.n0 (alloc.vec.Vec.deref s.types) = ok true
  n0 : t0 ≤ s.n0.val
  typesLen : s.n0.val ≤ s.types.val.length
  prefixV : s.types.val <+: V

theorem SiteOk.extend {V : List ssa.ValType} {t0 : Nat} {old new pad : List ssa.SsaInstr} {s : Site}
    (h : SiteOk V t0 old new pad s) (plen : pad.length = new.length) (o n p : List ssa.SsaInstr) :
    SiteOk V t0 (old ++ o) (new ++ n) (pad ++ p) s where
  pos := h.pos
  fits := by simp; have := h.fits; omega
  newAt j hj := by rw [List.getElem?_append_left (by have := h.fits; omega)]; exact h.newAt j hj
  padAt j hj := by rw [List.getElem?_append_left (by have := h.fits; omega)]; exact h.padAt j hj
  orig := List.mem_append_left _ h.orig
  ok := h.ok
  n0 := h.n0
  typesLen := h.typesLen
  prefixV := h.prefixV

/-- **Every site is a checked chunk in place.** -/
theorem Tri.sites_ok {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) : ∀ s ∈ sites, SiteOk V t0 old new pad s := by
  induction r with
  | nil => intro s h; cases h
  | keep i r ih =>
    intro s hs
    exact (ih s hs).extend r.length [i] [i] [i]
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (ih s hs).extend r.length [i] chunk.val (padOf i chunk.val.length)
    · simp only [List.mem_singleton] at hs
      subst hs
      have pos := Check.split_chunks_ok_pos ok
      rename_i old0 new0 pad0 t1 sites0
      refine ⟨by simpa [Site.len] using pos, by simp [Site.len], ?_, ?_, by simp, ok,
        by show t0 ≤ n0.val; have := r.t0_le; omega, by show n0.val ≤ types.val.length; omega, e3⟩
      · intro j hj
        show (new0 ++ chunk.val)[new0.length + j]? = some (chunk.val[j]'hj)
        rw [List.getElem?_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem hj
      · intro j hj
        show (pad0 ++ padOf i chunk.val.length)[new0.length + j]? = (padOf i chunk.val.length)[j]?
        rw [List.getElem?_append_right (by rw [r.length]; omega), r.length]
        simp

/-- **Rows outside the sites are kept**: the same instruction of `old` in all three. -/
theorem Tri.kept {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    ∀ j < new.length, (∃ s ∈ sites, s.k ≤ j ∧ j < s.k + s.len) ∨
      (∃ i ∈ old, new[j]? = some i ∧ pad[j]? = some i) := by
  induction r with
  | nil => intro j h; simp at h
  | keep i r ih =>
    rename_i old0 new0 pad0 t1 sites0
    intro j hj
    by_cases lt : j < new0.length
    · rcases ih j lt with h | ⟨i', hi, e1, e2⟩
      · exact .inl h
      · right
        refine ⟨i', List.mem_append_left _ hi, ?_, ?_⟩
        · rw [List.getElem?_append_left lt]; exact e1
        · rw [List.getElem?_append_left (by rw [r.length]; exact lt)]; exact e2
    · simp at hj
      have : j = new0.length := by omega
      subst this
      right
      refine ⟨i, by simp, by simp, ?_⟩
      rw [List.getElem?_append_right (by rw [r.length]), r.length]; simp
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    rename_i old0 new0 pad0 t1 sites0
    intro j hj
    by_cases lt : j < new0.length
    · rcases ih j lt with ⟨s, hs, h1, h2⟩ | ⟨i', hi, e1', e2'⟩
      · exact .inl ⟨s, List.mem_append_left _ hs, h1, h2⟩
      · right
        refine ⟨i', List.mem_append_left _ hi, ?_, ?_⟩
        · rw [List.getElem?_append_left lt]; exact e1'
        · rw [List.getElem?_append_left (by rw [r.length]; exact lt)]; exact e2'
    · left
      simp at hj
      refine ⟨⟨new0.length, i, chunk, n0, types⟩, by simp, ?_, ?_⟩
      · show new0.length ≤ j; omega
      · show j < new0.length + chunk.val.length; simpa using hj

/-- Sites are ordered and do not overlap. -/
theorem Tri.sites_sorted {V : List ssa.ValType} {t0 t : Nat} {old new pad : List ssa.SsaInstr}
    {sites : List Site} (r : Tri V t0 old new pad t sites) :
    sites.Pairwise (fun s s' => s.k + s.len ≤ s'.k) ∧ ∀ s ∈ sites, s.k + s.len ≤ new.length := by
  induction r with
  | nil => simp
  | keep i r ih =>
    refine ⟨ih.1, fun s hs => ?_⟩
    have := ih.2 s hs; simp; omega
  | split i chunk types n0 r e1 e2 e3 ok ih =>
    rename_i old0 new0 pad0 t1 sites0
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨ih.1, by simp, ?_⟩
      intro s hs s' hs'
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact ih.2 s hs
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · have := ih.2 s hs; simp; omega
      · simp only [List.mem_singleton] at hs; subst hs; simp [Site.len]

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows3
