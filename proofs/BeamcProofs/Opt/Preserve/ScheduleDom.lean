import BeamcProofs.Opt.Preserve.ScheduleFacts
import BeamcProofs.Opt.Preserve.DceUses
/-
  Path dominance after one scheduler swap.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)

/-- The node and position of an instruction definition site. -/
theorem site_instr_vals {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (spec : BuildSegmentsSpec f G) (rows : RowsFit f.blocks.val) {b i : Nat} {n : Std.U32}
    {p : Std.I64} (h : SiteAt f G (.instr b i) n p) :
    ∃ (hb : b < f.blocks.val.length) (hi : i < f.blocks.val[b].instrs.val.length),
      n.val = blockBase f b + segOffset f.blocks.val[b].instrs.val i +
        segEdgeCount f.blocks.val[b].instrs.val[i] ∧
      p.val = (if (edgeOf f.blocks.val[b].instrs.val[i]).isSome then -1 else (i : Int)) := by
  obtain ⟨bU, iU, hb, hi, base, segment, hbU, hiU, hbase, hseg, hpos⟩ := h
  subst hbU hiU
  obtain ⟨_, e⟩ := index_usize_getElem hbase
  have bv := spec.base_val bU.val hb
  have sv := spec.seg_of_val bU iU hb hi _ hseg
  have hilt := rows_instr_lt rows hb
  refine ⟨hb, hi, ?_⟩
  rcases hpos with ⟨hedge, hn, hp⟩ | ⟨t, cur, hedge, hc, hn, hp⟩
  · rw [instr_edge_eq] at hedge
    have he : edgeOf f.blocks.val[bU.val].instrs.val[iU.val] = none := Result.ok_injective hedge
    have v := add_u32_val hn
    subst e
    refine ⟨?_, ?_⟩
    · simp only [segEdgeCount, he, Option.isSome_none]; rw [v, bv, sv]; simp
    · rw [hp, i64_cast_val iU (by omega)]; simp [he]
  · rw [instr_edge_eq] at hedge
    have he : edgeOf f.blocks.val[bU.val].instrs.val[iU.val] = some t := Result.ok_injective hedge
    have v1 := add_u32_val hc
    have v2 := add_u32_val hn
    subst e
    refine ⟨?_, ?_⟩
    · simp only [segEdgeCount, he, Option.isSome_some]; rw [v2, v1, bv, sv]; simp
    · rw [hp]; simp [he]

theorem site_param_vals {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (spec : BuildSegmentsSpec f G) {b : Nat} {n : Std.U32} {p : Std.I64}
    (h : SiteAt f G (.param b) n p) (hb : b < f.blocks.val.length) :
    n.val = blockBase f b ∧ p.val = -1 := by
  obtain ⟨bU, hbU, hbase, hp⟩ := h
  subst hbU
  obtain ⟨_, e⟩ := index_usize_getElem hbase
  subst e
  exact ⟨spec.base_val bU.val hb, by rw [hp]; rfl⟩


/-! ### Walks through a segment with a single predecessor -/

/-- A walk to a segment whose only predecessor is `n` passes through `n` just before. -/
theorem walk_pred {G : ssa.verify.SegGraph} {n m : Nat} (hm : m ≠ 0)
    (inM : ∀ src, SegmentEdge G src m → src = n) {path : List Nat}
    (hw : SegmentWalk G m path) : ∃ rest, path = m :: rest ∧ SegmentWalk G n rest := by
  cases hw with
  | entry => exact absurd rfl hm
  | next hp he => exact ⟨_, rfl, inM _ he ▸ hp⟩

/-- Everything dominating the single predecessor dominates the segment. -/
theorem PathDom.of_pred {G : ssa.verify.SegGraph} {a n m : Nat} (hm : m ≠ 0)
    (inM : ∀ src, SegmentEdge G src m → src = n) (h : PathDom G a n) : PathDom G a m := by
  intro path hw
  obtain ⟨rest, rfl, hr⟩ := walk_pred hm inM hw
  exact List.mem_cons_of_mem _ (h rest hr)

theorem PathDom.pred_self {G : ssa.verify.SegGraph} {n m : Nat} (hm : m ≠ 0)
    (inM : ∀ src, SegmentEdge G src m → src = n) : PathDom G n m :=
  PathDom.of_pred hm inM (PathDom.refl G n)

/-- Removing a detour `n → m → T` through a segment `m` whose only predecessor is `n`, when
`n → T` is also an edge. -/
theorem walk_detour {G : ssa.verify.SegGraph} {n m m2 T : Nat} (hm : m ≠ 0)
    (inM : ∀ src, SegmentEdge G src m → src = n)
    (outM : ∀ dst, SegmentEdge G m dst → dst = m2 ∨ dst = T)
    (eNT : SegmentEdge G n T) (hT : T ≠ m) (hnm : n ≠ m) :
    ∀ k x path, path.length = k → SegmentWalk G x path → x ≠ m →
      m2 ∈ path ∨ ∃ path', SegmentWalk G x path' ∧ m ∉ path' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x path hk hw hx
    cases hw with
    | entry => exact .inr ⟨[0], .entry, by simpa using fun e => hx e.symm⟩
    | @next src p _ hp he =>
      by_cases hs : src = m
      · subst hs
        rcases outM _ he with rfl | rfl
        · exact .inl (List.mem_cons_self ..)
        · obtain ⟨rest, rfl, hr⟩ := walk_pred hm inM hp
          rcases ih rest.length (by simp at hk; omega) n rest rfl hr hnm with h | ⟨p', hp', hm'⟩
          · exact .inl (by simp [h])
          · exact .inr ⟨_, .next hp' eNT, by simp [hm', Ne.symm hT]⟩
      · rcases ih p.length (by simp at hk; omega) src p rfl hp hs with h | ⟨p', hp', hm'⟩
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨_, .next hp' he, by simp [hm', Ne.symm hx]⟩

/-- A segment `m` with a single predecessor `n` and successors `m2`, `T`, where `n → T`
is an edge: whatever `m` strictly dominates, `m2` dominates. -/
theorem PathDom.through {G : ssa.verify.SegGraph} {n m m2 T u : Nat} (hm : m ≠ 0)
    (inM : ∀ src, SegmentEdge G src m → src = n)
    (outM : ∀ dst, SegmentEdge G m dst → dst = m2 ∨ dst = T)
    (eNT : SegmentEdge G n T) (hT : T ≠ m) (hnm : n ≠ m) (h : PathDom G m u) (hu : u ≠ m) :
    PathDom G m2 u := by
  intro path hw
  rcases walk_detour hm inM outM eNT hT hnm _ u path rfl hw hu with h' | ⟨p', hp', hm'⟩
  · exact h'
  · exact absurd (h p' hp') hm'

/-- A segment dominated by its own single successor is unreachable. -/
theorem unreachable_of_cycle {G : ssa.verify.SegGraph} {n m : Nat} (hm : m ≠ 0) (hnm : n ≠ m)
    (inM : ∀ src, SegmentEdge G src m → src = n) (eNM : SegmentEdge G n m)
    (h : PathDom G m n) : ¬ Reachable G n := by
  intro hr
  exact PathDom.antisymm hnm (PathDom.pred_self hm inM) h (hr.edge eNM) |>.elim


/-! ### Definition sites as block positions -/

/-- The block-relative segment offset of a definition: a parameter sits at offset `0`, an
instruction `k` at the start of the segment after it (`segOffset (k + 1)`). -/
def locOffset (f : ssa.SsaFunction) : DefLoc → Nat
  | .param _ => 0
  | .instr b k => segOffset ((f.blocks.val[b]?.map (·.instrs.val)).getD []) (k + 1)

/-- A definition site's node, from its location. -/
theorem site_node {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (spec : BuildSegmentsSpec f G) (rows : RowsFit f.blocks.val) {v : Nat} {l : DefLoc}
    {n : Std.U32} {p : Std.I64} (hd : DefinedAt f v l) (h : SiteAt f G l n p) :
    ∃ hb : l.block < f.blocks.val.length,
      n.val = blockBase f l.block + locOffset f l ∧
      locOffset f l ≤ segOffset f.blocks.val[l.block].instrs.val
        f.blocks.val[l.block].instrs.val.length ∧
      ∃ k ≤ f.blocks.val[l.block].instrs.val.length,
        locOffset f l = segOffset f.blocks.val[l.block].instrs.val k := by
  cases l with
  | param b =>
    obtain ⟨hb, _⟩ := hd
    obtain ⟨hn, _⟩ := site_param_vals spec h hb
    exact ⟨hb, by simp [locOffset, DefLoc.block, hn], by simp [locOffset, DefLoc.block],
      0, Nat.zero_le _, by simp [locOffset, segOffset_zero]⟩
  | instr b k =>
    obtain ⟨hb, hk, hn, _⟩ := site_instr_vals spec rows h
    have hget : (f.blocks.val[b]?.map (·.instrs.val)).getD [] = f.blocks.val[b].instrs.val := by
      simp [List.getElem?_eq_getElem hb]
    have hs := segOffset_succ hk
    refine ⟨hb, ?_, ?_, k + 1, hk, ?_⟩
    · simp only [locOffset, DefLoc.block, hget]; rw [hn, hs]; omega
    · simp only [locOffset, DefLoc.block, hget]; exact segOffset_mono hk
    · simp only [locOffset, DefLoc.block, hget]

/-- The position of a definition site: `-1`, or the index of an edge-free instruction. -/
theorem site_pos {f : ssa.SsaFunction} {G : ssa.verify.SegGraph}
    (spec : BuildSegmentsSpec f G) (rows : RowsFit f.blocks.val) {v : Nat} {l : DefLoc}
    {n : Std.U32} {p : Std.I64} (hd : DefinedAt f v l) (h : SiteAt f G l n p) :
    p.val = -1 ∨ ∃ b k, ∃ hb : b < f.blocks.val.length, ∃ hk : k < f.blocks.val[b].instrs.val.length,
      l = .instr b k ∧ edgeOf f.blocks.val[b].instrs.val[k] = none ∧ p.val = k := by
  cases l with
  | param b =>
    obtain ⟨hb, _⟩ := hd
    exact .inl (site_param_vals spec h hb).2
  | instr b k =>
    obtain ⟨hb, hk, _, hp⟩ := site_instr_vals spec rows h
    cases he : edgeOf f.blocks.val[b].instrs.val[k] with
    | none => exact .inr ⟨b, k, hb, hk, rfl, he, by rw [hp]; simp [he]⟩
    | some t => exact .inl (by rw [hp]; simp [he])


/-! ### The swap's effect on one use, as segment arithmetic

`nf, pdf` / `ng, pdg`: the definition's node and position before / after the swap;
`uf, upf` / `ug, upg`: the use's. `n` is the segment holding the first swapped instruction. -/

/-- A use `u` is preceded by a definition at `(d, pd)`, positions as integers. -/
def PrecedesAt (G : ssa.verify.SegGraph) (d : Nat) (pd : Int) (u : Nat) (pu : Int) : Prop :=
  PathDom G d u ∧ (d = u → pd < pu)

/-- The swap of two edge-free instructions at positions `j, j + 1` of segment `n`. -/
theorem swap_core_plain {G : ssa.verify.SegGraph} {n j : Nat} {nf ng uf ug : Nat}
    {pdf pdg upf upg : Int}
    (hdef : (ng = nf ∧ pdg = pdf ∧ (nf = n → pdf ≠ j)) ∨
      (nf = n ∧ ng = n ∧ pdf = j ∧ pdg = j + 1) ∨ (nf = n ∧ ng = n ∧ pdf = j + 1 ∧ pdg = j))
    (huse : (ug = uf ∧ upg = upf ∧ (uf = n → upf ≠ j + 1 ∧ upf ≠ j)) ∨
      (uf = n ∧ ug = n ∧ upf = j ∧ upg = j + 1) ∨ (uf = n ∧ ug = n ∧ upf = j + 1 ∧ upg = j))
    (exclL : ¬ (nf = n ∧ pdf = j ∧ pdg = j + 1 ∧ uf = n ∧ upf = j + 1 ∧ upg = j))
    (exclR : ¬ (nf = n ∧ pdf = j + 1 ∧ pdg = j ∧ uf = n ∧ upf = j ∧ upg = j + 1))
    (h : PrecedesAt G nf pdf uf upf) : PrecedesAt G ng pdg ug upg := by
  obtain ⟨hp, ho⟩ := h
  rcases hdef with ⟨d1, d2, hd⟩ | ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩ <;>
  rcases huse with ⟨u1, u2, hu⟩ | ⟨u0, u1, u2, u3⟩ | ⟨u0, u1, u2, u3⟩
  · rw [d1, d2, u1, u2]; exact ⟨hp, ho⟩
  · rw [d1, d2, u1, u3]; rw [u0] at hp ho
    exact ⟨hp, fun e => by have := ho e; omega⟩
  · rw [d1, d2, u1, u3]; rw [u0] at hp ho
    exact ⟨hp, fun e => by have := ho e; have := hd e; omega⟩
  · rw [d1, d3, u1, u2]; rw [d0] at hp ho
    exact ⟨hp, fun e => by
      have h1 := ho e; have h2 := (hu e.symm).1; omega⟩
  · exact absurd (ho (by omega)) (by omega)
  · exact absurd ⟨d0, d2, d3, u0, u2, u3⟩ exclL
  · rw [d1, d3, u1, u2]; rw [d0] at hp ho
    exact ⟨hp, fun e => by have := ho e; omega⟩
  · exact absurd ⟨d0, d2, d3, u0, u2, u3⟩ exclR
  · exact absurd (ho (by omega)) (by omega)

/-- The swap of two instructions with the same exception edge `n → T`: `L` ends segment `n`,
`R` is alone in segment `n + 1`, and `n + 2` follows. -/
theorem swap_core_edge {G : ssa.verify.SegGraph} {n T : Nat} {j : Int} {nf ng uf ug : Nat}
    {pdf pdg upf upg : Int}
    (inM1 : ∀ src, SegmentEdge G src (n + 1) → src = n)
    (inM2 : ∀ src, SegmentEdge G src (n + 2) → src = n + 1)
    (outM1 : ∀ dst, SegmentEdge G (n + 1) dst → dst = n + 2 ∨ dst = T)
    (eNT : SegmentEdge G n T) (eN1 : SegmentEdge G n (n + 1)) (eN2 : SegmentEdge G (n + 1) (n + 2))
    (hT : T ≠ n + 1)
    (hdef : (ng = nf ∧ pdg = pdf ∧ nf ≠ n + 1 ∧ (nf = n → pdf < j)) ∨
      (nf = n + 1 ∧ ng = n + 2 ∧ pdf = -1 ∧ pdg = -1) ∨
      (nf = n + 2 ∧ ng = n + 1 ∧ pdf = -1 ∧ pdg = -1))
    (huse : (ug = uf ∧ upg = upf ∧ uf ≠ n + 1 ∧ 0 ≤ upf) ∨
      (uf = n ∧ ug = n + 1 ∧ upf = j ∧ upg = j + 1) ∨
      (uf = n + 1 ∧ ug = n ∧ upf = j + 1 ∧ upg = j))
    (exclL : ¬ (nf = n + 1 ∧ ng = n + 2 ∧ uf = n + 1 ∧ ug = n))
    (exclR : ¬ (nf = n + 2 ∧ ng = n + 1 ∧ uf = n ∧ ug = n + 1))
    (h : PrecedesAt G nf pdf uf upf) : PrecedesAt G ng pdg ug upg := by
  obtain ⟨hp, ho⟩ := h
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  rcases hdef with ⟨d1, d2, hne, hlt⟩ | ⟨d0, d1, d2, d3⟩ | ⟨d0, d1, d2, d3⟩ <;>
  rcases huse with ⟨u1, u2, hu, hpos⟩ | ⟨u0, u1, u2, u3⟩ | ⟨u0, u1, u2, u3⟩
  -- other definition
  · rw [d1, d2, u1, u2]; exact ⟨hp, ho⟩
  · rw [d1, u1]; rw [u0] at hp
    exact ⟨PathDom.of_pred h1 inM1 hp, fun e => absurd e hne⟩
  · rw [d1, d2, u1, u3]; rw [u0] at hp
    exact ⟨PathDom.pred hp hne eN1, fun e => by have := hlt e; omega⟩
  -- the left result moves from `n + 1` to `n + 2`
  · rw [d1, d3, u1, u2]; rw [d0] at hp
    exact ⟨PathDom.through h1 inM1 outM1 eNT hT (by omega) hp (fun e => hu e), fun _ => by omega⟩
  · rw [d1, d3, u1]; rw [d0, u0] at hp
    have un : ¬ Reachable G n := unreachable_of_cycle h1 (by omega) inM1 eN1 hp
    refine ⟨fun path hw => ?_, fun e => by omega⟩
    obtain ⟨rest, _, hr⟩ := walk_pred h1 inM1 hw
    exact absurd ⟨rest, hr⟩ un
  · exact absurd ⟨d0, d1, u0, u1⟩ exclL
  -- the right result moves from `n + 2` to `n + 1`
  · rw [d1, d3, u1]; rw [d0] at hp
    refine ⟨fun path hw => ?_, fun e => absurd e.symm hu⟩
    obtain ⟨r, hs, hr⟩ := walk_suffix hw (hp path hw)
    obtain ⟨rest, rfl, hrest⟩ := walk_pred h2 inM2 hr
    obtain ⟨rest', rfl, _⟩ := walk_pred h1 inM1 hrest
    exact hs.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact absurd ⟨d0, d1, u0, u1⟩ exclR
  · rw [d1, d3, u1]; rw [d0, u0] at hp
    have un : ¬ Reachable G (n + 1) := unreachable_of_cycle h2 (by omega) inM2 eN2 hp
    exact ⟨fun path hw => absurd ⟨_, .next hw eN1⟩ un, fun e => by omega⟩

/-- The edge structure around a swap of two instructions sharing the exception edge to `T`:
`n → n + 1` (fall-through), `n → T` (first instruction's exit), `n + 1 → n + 2`, `n + 1 → T`,
and nothing else enters `n + 1` or `n + 2`. -/
structure SwapEdges (G : ssa.verify.SegGraph) (n T : Nat) : Prop where
  inM1 : ∀ src, SegmentEdge G src (n + 1) → src = n
  inM2 : ∀ src, SegmentEdge G src (n + 2) → src = n + 1
  outM1 : ∀ dst, SegmentEdge G (n + 1) dst → dst = n + 2 ∨ dst = T
  eNT : SegmentEdge G n T
  eN1 : SegmentEdge G n (n + 1)
  eN2 : SegmentEdge G (n + 1) (n + 2)
  hT : T ≠ n + 1


/-- Combining the classification of a use and of its definition across a swap. -/
theorem swap_combine {G : ssa.verify.SegGraph} {B s c j : Nat} {exit : Option ssa.BlockId}
    {T : ssa.BlockId → Nat} {nf ng uf ug : Nat} {pf pg upf upg : Int} {VL VR UL UR : Prop}
    (hcx : c = if exit.isSome then 1 else 0)
    (edges : ∀ t, exit = some t → SwapEdges G (B + s) (T t))
    (useC : (uf = B + s ∧ ug = B + s + c ∧ upf = j ∧ upg = j + 1 ∧ UL) ∨
      (uf = B + s + c ∧ ug = B + s ∧ upf = j + 1 ∧ upg = j ∧ UR) ∨
      (ug = uf ∧ upg = upf ∧ 0 ≤ upf ∧
        (uf = B + s → upf ≠ j ∧ upf ≠ j + 1) ∧ (c = 1 → uf ≠ B + s + 1)))
    (defC : (ng = nf ∧ pg = pf ∧ (nf = B + s → pf ≠ j) ∧
        (c = 1 → nf ≠ B + s + 1 ∧ (nf = B + s → pf < j))) ∨
      (VL ∧ nf = B + s + c ∧ ng = B + s + c + c ∧
        pf = (if exit.isSome then -1 else (j : Int)) ∧
        pg = (if exit.isSome then -1 else ((j + 1 : Nat) : Int))) ∨
      (VR ∧ nf = B + s + c + c ∧ ng = B + s + c ∧
        pf = (if exit.isSome then -1 else ((j + 1 : Nat) : Int)) ∧
        pg = (if exit.isSome then -1 else (j : Int))))
    (exclL : UR → VL → False) (exclR : UL → VR → False)
    (fkey : PrecedesAt G nf pf uf upf) : PrecedesAt G ng pg ug upg := by
  rw [hcx] at defC useC
  cases hex : exit with
  | none =>
    simp only [hex, Option.isSome_none, Bool.false_eq_true, ite_false] at defC useC hcx
    refine swap_core_plain (n := B + s) (j := j) ?_ ?_ ?_ ?_ fkey
    · rcases defC with ⟨a1, a2, a3, _⟩ | ⟨_, a1, a2, a3, a4⟩ | ⟨_, a1, a2, a3, a4⟩
      · exact .inl ⟨a1, a2, a3⟩
      · exact .inr (.inl ⟨by omega, by omega, a3, by rw [a4]; push_cast; ring⟩)
      · exact .inr (.inr ⟨by omega, by omega, by rw [a3]; push_cast; ring, a4⟩)
    · rcases useC with ⟨a1, a2, a3, a4, _⟩ | ⟨a1, a2, a3, a4, _⟩ | ⟨a1, a2, _, a4, _⟩
      · exact .inr (.inl ⟨by omega, by omega, by omega, by omega⟩)
      · exact .inr (.inr ⟨by omega, by omega, by omega, by omega⟩)
      · exact .inl ⟨a1, a2, fun e => by have := a4 e; omega⟩
    · rintro ⟨e1, e2, e3, e4, e5, e6⟩
      rcases defC with ⟨_, a2, _⟩ | ⟨hvl, _⟩ | ⟨_, _, _, a3, _⟩
      · omega
      · rcases useC with ⟨_, _, a3, _⟩ | ⟨_, _, _, _, hU⟩ | ⟨_, a2, _⟩
        · omega
        · exact exclL hU hvl
        · omega
      · push_cast at a3; omega
    · rintro ⟨e1, e2, e3, e4, e5, e6⟩
      rcases defC with ⟨_, a2, _⟩ | ⟨_, _, _, a3, _⟩ | ⟨hvr, _⟩
      · omega
      · omega
      · rcases useC with ⟨_, _, _, _, hU⟩ | ⟨_, _, a3, _⟩ | ⟨_, a2, _⟩
        · exact exclR hU hvr
        · push_cast at a3; omega
        · omega
  | some t =>
    simp only [hex, Option.isSome_some, ite_true] at defC useC hcx
    have E := edges t hex
    refine swap_core_edge (n := B + s) (T := T t) (j := (j : Int))
      E.inM1 E.inM2 E.outM1 E.eNT E.eN1 E.eN2 E.hT ?_ ?_ ?_ ?_ fkey
    · rcases defC with ⟨a1, a2, _, a4⟩ | ⟨_, a1, a2, a3, a4⟩ | ⟨_, a1, a2, a3, a4⟩
      · exact .inl ⟨a1, a2, (a4 trivial).1, (a4 trivial).2⟩
      · exact .inr (.inl ⟨by omega, by omega, a3, a4⟩)
      · exact .inr (.inr ⟨by omega, by omega, a3, a4⟩)
    · rcases useC with ⟨a1, a2, a3, a4, _⟩ | ⟨a1, a2, a3, a4, _⟩ | ⟨a1, a2, a3, _, a5⟩
      · exact .inr (.inl ⟨by omega, by omega, by omega, by push_cast; omega⟩)
      · exact .inr (.inr ⟨by omega, by omega, by push_cast; omega, by omega⟩)
      · exact .inl ⟨a1, a2, a5 trivial, a3⟩
    · rintro ⟨e1, e2, e3, e4⟩
      rcases defC with ⟨a1, _⟩ | ⟨hvl, _⟩ | ⟨_, a1, a2, _⟩
      · omega
      · rcases useC with ⟨a1, _⟩ | ⟨_, _, _, _, hU⟩ | ⟨a1, _⟩
        · omega
        · exact exclL hU hvl
        · omega
      · omega
    · rintro ⟨e1, e2, e3, e4⟩
      rcases defC with ⟨a1, _⟩ | ⟨_, a1, a2, _⟩ | ⟨hvr, _⟩
      · omega
      · omega
      · rcases useC with ⟨_, _, _, _, hU⟩ | ⟨a1, _⟩ | ⟨a1, _⟩
        · exact exclR hU hvr
        · omega
        · omega


end BeamcProofs.Opt.Preserve
