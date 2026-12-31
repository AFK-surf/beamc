import BeamcProofs.Opt.Preserve.DefSite
import BeamcProofs.Opt.Preserve.Facts
/-
  Moving a preceded use from one function to another.

  A use preceded by its definition in the source stays preceded in the target when the
  target defines the value at the image of its source location, in the same segment node,
  still before the use when they share a segment, and every entry walk of the target's
  segment graph is one of the source's.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions)

theorem definedAt_mem {f : ssa.SsaFunction} {v : ssa.ValId} {l : DefLoc} (h : DefinedAt f v.val l) :
    v ∈ f.blocks.val.flatMap verifierBlockDefinitions := by
  obtain ⟨hb, x, hx, e⟩ := definedAt_block h
  have := valId_ext e; subst this
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hb, hx⟩

theorem segmentEdge_congr {g g' : ssa.verify.SegGraph} (hs : g'.sstart = g.sstart)
    (hl : g'.slist = g.slist) : SegmentEdge g' = SegmentEdge g := by
  funext a b
  unfold SegmentEdge
  rw [hs, hl]

theorem segmentWalk_of_edges {g g' : ssa.verify.SegGraph}
    (he : ∀ a b, SegmentEdge g' a b → SegmentEdge g a b) {n : Nat} {path : List Nat}
    (h : SegmentWalk g' n path) : SegmentWalk g n path := by
  induction h with
  | entry => exact .entry
  | next _ hedge ih => exact .next ih (he _ _ hedge)

theorem precedes_transfer {f g : ssa.SsaFunction} {G G' : ssa.verify.SegGraph}
    {defs defs' : ssa.verify.Defs}
    (sound' : DefTableSound defs' (SsaDefSite g G'))
    (nodup' : (g.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (complete' : ∀ x ∈ g.blocks.val.flatMap verifierBlockDefinitions,
      ∃ node, defs'.node.val[x.val]? = some node ∧ node ≠ ssa.verify.NONE)
    (walks : ∀ n path, SegmentWalk G' n path → SegmentWalk G n path)
    {v : ssa.ValId} {node : Std.U32} {pos pos' : Std.I64}
    (hc : Precedes f G defs v node pos)
    (image : ∀ l n p, DefinedAt f v.val l → SiteAt f G l n p →
      ∃ l' p', DefinedAt g v.val l' ∧ SiteAt g G' l' n p' ∧
        (n = node → p.val < pos.val → p'.val < pos'.val)) :
    Precedes g G' defs' v node pos' := by
  obtain ⟨hv, hp, site, hpaths, horder⟩ := hc
  obtain ⟨l, hdef, hsite⟩ := site_loc site
  obtain ⟨l', p', hdef', hsite', hord⟩ := image l _ _ hdef hsite
  obtain ⟨n'', hn'', hne''⟩ := complete' v (definedAt_mem hdef')
  obtain ⟨hlen', hsound'⟩ := sound'
  have hv' : v.val < defs'.node.val.length := (List.getElem?_eq_some_iff.mp hn'').1
  have hvp' : v.val < defs'.pos.val.length := by omega
  have site' := hsound' v.val _ _ hn'' (List.getElem?_eq_getElem hvp') hne''
  obtain ⟨l'', hdef'', hsite''⟩ := site_loc site'
  cases definedAt_unique nodup' hdef' hdef''
  obtain ⟨hn, hpos⟩ := siteAt_det hsite'' hsite'
  have hnode : defs'.node.val[v.val] = defs.node.val[v.val] := by
    have := (List.getElem?_eq_some_iff.mp hn'').2
    rw [this, hn]
  refine ⟨hv', hvp', ?_, fun path hw => ?_, fun same => ?_⟩
  · have := (List.getElem?_eq_some_iff.mp hn'').2
    rw [this]; exact site'
  · rw [hnode]; exact hpaths path (walks _ _ hw)
  · rw [hpos]
    exact hord (hnode ▸ same) (horder (hnode ▸ same))


/-! ### Path dominance on a segment graph

What the interval certificate gave its consumers (closure under predecessors, the entry,
transitivity, no cycles), stated on entry walks. -/

/-- `a` lies on every entry walk to `b`. -/
def PathDom (g : ssa.verify.SegGraph) (a b : Nat) : Prop :=
  ∀ path, SegmentWalk g b path → a ∈ path

/-- `b` is reachable from the entry. -/
def Reachable (g : ssa.verify.SegGraph) (b : Nat) : Prop := ∃ path, SegmentWalk g b path

/-- The segment graph of `f` exists, and every block of `f` starts at a segment reachable from
its entry. `remove_unreachable` establishes this (`prune_reachable`); `merge_blocks` needs it. -/
def AllReachable (f : ssa.SsaFunction) : Prop :=
  ∃ G, ssa.verify.build_segments f = ok G ∧
    ∀ b (hb : b < f.blocks.val.length), Reachable G (blockBase f b)

theorem AllReachable.reach {f : ssa.SsaFunction} (h : AllReachable f) {G : ssa.verify.SegGraph}
    (run : ssa.verify.build_segments f = ok G) :
    ∀ b (hb : b < f.blocks.val.length), Reachable G (blockBase f b) := by
  obtain ⟨G0, run0, hall⟩ := h
  cases Result.ok_injective (run0.symm.trans run)
  exact hall

theorem walk_head {g : ssa.verify.SegGraph} {n : Nat} {path : List Nat}
    (h : SegmentWalk g n path) : path.head? = some n := by
  cases h with
  | entry => rfl
  | next _ _ => rfl

/-- A walk through `x` has a suffix that is a walk ending at `x`. -/
theorem walk_suffix {g : ssa.verify.SegGraph} {n : Nat} {path : List Nat}
    (h : SegmentWalk g n path) {x : Nat} (hx : x ∈ path) :
    ∃ r, r <:+ path ∧ SegmentWalk g x r := by
  induction h with
  | entry =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨[0], List.suffix_refl _, .entry⟩
  | @next src path dst hw he ih =>
    by_cases hd : x = dst
    · subst hd
      exact ⟨_, List.suffix_refl _, .next hw he⟩
    · have hx' : x ∈ path := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hd
        · exact h
      obtain ⟨r, hr, hw'⟩ := ih hx'
      exact ⟨r, hr.trans (List.suffix_cons _ _), hw'⟩

/-- A suffix walk to a different segment is strictly shorter. -/
theorem walk_suffix_lt {g : ssa.verify.SegGraph} {n x : Nat} {path r : List Nat}
    (hw : SegmentWalk g n path) (hr : SegmentWalk g x r) (hs : r <:+ path) (hne : x ≠ n) :
    r.length < path.length := by
  rcases Nat.lt_or_eq_of_le hs.length_le with h | h
  · exact h
  · have := hs.eq_of_length h
    subst this
    have := (walk_head hw).symm.trans (walk_head hr)
    exact absurd (Option.some.inj this).symm hne

theorem PathDom.refl (g : ssa.verify.SegGraph) (a : Nat) : PathDom g a a := fun _ hw => by
  have := walk_head hw
  cases hw with
  | entry => simp
  | next _ _ => simp

theorem PathDom.trans {g : ssa.verify.SegGraph} {a b c : Nat} (hab : PathDom g a b)
    (hbc : PathDom g b c) : PathDom g a c := by
  intro path hw
  obtain ⟨r, hs, hr⟩ := walk_suffix hw (hbc path hw)
  exact hs.subset (hab r hr)

/-- Closure under predecessors: a strict dominator of `dst` dominates each predecessor. -/
theorem PathDom.pred {g : ssa.verify.SegGraph} {a src dst : Nat} (h : PathDom g a dst)
    (hne : a ≠ dst) (he : SegmentEdge g src dst) : PathDom g a src := by
  intro path hw
  rcases List.mem_cons.mp (h _ (.next hw he)) with h | h
  · exact absurd h hne
  · exact h

/-- Only the entry dominates the entry. -/
theorem PathDom.entry {g : ssa.verify.SegGraph} {a : Nat} (h : PathDom g a 0) : a = 0 := by
  simpa using h [0] .entry

/-- Reachability is closed under edges. -/
theorem Reachable.edge {g : ssa.verify.SegGraph} {src dst : Nat} (h : Reachable g src)
    (he : SegmentEdge g src dst) : Reachable g dst := by
  obtain ⟨path, hw⟩ := h
  exact ⟨_, .next hw he⟩

/-- No two distinct reachable segments dominate each other. -/
theorem PathDom.antisymm {g : ssa.verify.SegGraph} {a b : Nat} (hne : a ≠ b)
    (hab : PathDom g a b) (hba : PathDom g b a) (hb : Reachable g b) : False := by
  obtain ⟨path, hw⟩ := hb
  induction hlen : path.length using Nat.strong_induction_on generalizing path with
  | _ k ih =>
    obtain ⟨ra, hsa, hwa⟩ := walk_suffix hw (hab path hw)
    have hlt1 := walk_suffix_lt hw hwa hsa hne
    obtain ⟨rb, hsb, hwb⟩ := walk_suffix hwa (hba ra hwa)
    have hle := hsb.length_le
    exact ih rb.length (by omega) rb hwb rfl

end BeamcProofs.Opt.Preserve
