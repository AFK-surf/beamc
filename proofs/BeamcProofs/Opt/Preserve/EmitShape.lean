import BeamcProofs.Opt.Preserve.DeleteShape
/-
  Emitting instructions: the shape of the output.

  Each source instruction `i` of block `b` becomes an expansion `ex b i`: fresh definitions
  without edges, then an optional replacement. A replacement defines what the source defined and
  keeps the source's edge or drops it. The output block is the concatenation of the expansions
  (`emitList`); ids, parameters, terminators and the header are kept, and `val_types` may only
  grow (old slots keep their types).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)

/-! ### Concatenated expansions -/

section EmitList

variable {α : Type}

/-- The concatenation of `S 0, …, S (n - 1)`. -/
def emitList (S : Nat → List α) (n : Nat) : List α := (List.range n).flatMap S

theorem emitList_zero (S : Nat → List α) : emitList S 0 = [] := rfl

theorem emitList_succ (S : Nat → List α) (n : Nat) :
    emitList S (n + 1) = emitList S n ++ S n := by
  simp [emitList, List.range_succ, List.flatMap_append]

theorem emitList_prefix (S : Nat → List α) {i : Nat} :
    ∀ n, i ≤ n → ∃ rest, emitList S n = emitList S i ++ rest
  | 0, h => by
    have : i = 0 := by omega
    subst this; exact ⟨[], by simp⟩
  | n + 1, h => by
    by_cases e : i = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := emitList_prefix S (i := i) n (by omega)
      exact ⟨rest ++ S n, by rw [emitList_succ, hr, List.append_assoc]⟩

theorem emitList_split (S : Nat → List α) {i n : Nat} (h : i < n) :
    ∃ rest, emitList S n = emitList S i ++ S i ++ rest := by
  obtain ⟨rest, hr⟩ := emitList_prefix S n (show i + 1 ≤ n by omega)
  exact ⟨rest, by rw [hr, emitList_succ]⟩

theorem emitList_length_mono (S : Nat → List α) {i j : Nat} (h : i ≤ j) :
    (emitList S i).length ≤ (emitList S j).length := by
  obtain ⟨rest, hr⟩ := emitList_prefix S j h
  rw [hr, List.length_append]; omega

theorem emitList_length_succ (S : Nat → List α) (i : Nat) :
    (emitList S (i + 1)).length = (emitList S i).length + (S i).length := by
  rw [emitList_succ, List.length_append]

/-- Reading inside the expansion of `i`. -/
theorem emitList_at (S : Nat → List α) {i n r : Nat} (h : i < n) (hr : r < (S i).length) :
    ∃ hk : (emitList S i).length + r < (emitList S n).length,
      (emitList S n)[(emitList S i).length + r] = (S i)[r] := by
  obtain ⟨rest, he⟩ := emitList_split S h
  have hk : (emitList S i).length + r < (emitList S n).length := by
    rw [he]; simp; omega
  refine ⟨hk, ?_⟩
  have e : (emitList S n)[(emitList S i).length + r]? = (S i)[r]? := by
    rw [he, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hr]
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hr] at e
  exact Option.some.inj e

/-- Every position of the concatenation lies in one expansion. -/
theorem emitList_decomp (S : Nat → List α) :
    ∀ n k, k < (emitList S n).length →
      ∃ i < n, ∃ r < (S i).length, k = (emitList S i).length + r
  | 0, k, hk => by simp [emitList] at hk
  | n + 1, k, hk => by
    rw [emitList_succ, List.length_append] at hk
    by_cases h : k < (emitList S n).length
    · obtain ⟨i, hi, r, hr, e⟩ := emitList_decomp S n k h
      exact ⟨i, by omega, r, hr, e⟩
    · exact ⟨n, by omega, k - (emitList S n).length, by omega, by omega⟩

end EmitList

theorem segOffset_concat (a b : List ssa.SsaInstr) (k : Nat) :
    segOffset (a ++ b) (a.length + k) = segOffset a a.length + segOffset b k := by
  induction a with
  | nil => simp [segOffset]
  | cons x xs ih =>
    simp only [segOffset, List.cons_append, List.length_cons] at ih ⊢
    rw [show xs.length + 1 + k = (xs.length + k) + 1 by omega, List.take_succ_cons,
      List.take_succ_cons]
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; omega

theorem segOffset_concat_left (a b : List ssa.SsaInstr) {k : Nat} (hk : k ≤ a.length) :
    segOffset (a ++ b) k = segOffset a k := by
  unfold segOffset
  rw [List.take_append_of_le_length hk]

/-- The edge count of a list. -/
def edgeTotal (l : List ssa.SsaInstr) : Nat := segOffset l l.length

theorem edgeTotal_append (a b : List ssa.SsaInstr) :
    edgeTotal (a ++ b) = edgeTotal a + edgeTotal b := by
  unfold edgeTotal segOffset
  rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _),
    List.take_of_length_le (Nat.le_refl _), List.map_append, List.sum_append]

theorem segOffset_le_length (l : List ssa.SsaInstr) (k : Nat) : segOffset l k ≤ k := by
  unfold segOffset
  have h3 := List.length_take_le k l
  suffices h : ∀ m : List ssa.SsaInstr, (m.map segEdgeCount).sum ≤ m.length by
    have := h (l.take k); omega
  intro m
  induction m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : segEdgeCount x ≤ 1 := by unfold segEdgeCount; split <;> omega
    omega

theorem blockSegCount_le_rows (blk : ssa.SsaBlock) : blockSegCount blk ≤ blk.instrs.val.length + 1 := by
  unfold blockSegCount
  have := segOffset_le_length blk.instrs.val blk.instrs.val.length
  omega

theorem blockBase_le_take_rows (h : ssa.SsaFunction) (b : Nat) :
    blockBase h b ≤ ((h.blocks.val.take b).map fun blk => blk.instrs.val.length + 1).sum := by
  unfold blockBase
  generalize h.blocks.val.take b = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := blockSegCount_le_rows x
    omega

theorem segOffset_full (l : List ssa.SsaInstr) {k : Nat} (hk : l.length ≤ k) :
    segOffset l k = edgeTotal l := by
  unfold edgeTotal segOffset; rw [List.take_of_length_le hk, List.take_of_length_le (Nat.le_refl _)]

/-! ### Expansions -/

/-- What one source instruction becomes: fresh definitions, then an optional replacement. -/
structure Expansion where
  fresh : List ssa.SsaInstr
  repl : Option ssa.SsaInstr

def Expansion.out (e : Expansion) : List ssa.SsaInstr := e.fresh ++ e.repl.toList

/-- `g` is `f` with each instruction `i` of block `b` expanded to `(ex b i).out`. -/
structure Emission (f g : ssa.SsaFunction) (ex : Nat → Nat → Expansion) : Prop where
  header : g = { f with blocks := g.blocks, val_types := g.val_types }
  length : g.blocks.val.length = f.blocks.val.length
  id : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].id = f.blocks.val[b].id
  params : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].params = f.blocks.val[b].params
  term : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].term = f.blocks.val[b].term
  types : ∀ v (hv : v < f.val_types.val.length),
    ∃ hv' : v < g.val_types.val.length, g.val_types.val[v] = f.val_types.val[v]
  instrs : ∀ b (hf : b < f.blocks.val.length) (hg : b < g.blocks.val.length),
    g.blocks.val[b].instrs.val = emitList (fun i => (ex b i).out) f.blocks.val[b].instrs.val.length
  freshEdge : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
    ∀ x ∈ (ex b i).fresh, edgeOf x = none
  replDst : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length) r,
    (ex b i).repl = some r → verifierDestinations r = verifierDestinations f.blocks.val[b].instrs.val[i]
  replEdge : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length) r,
    (ex b i).repl = some r → edgeOf r = edgeOf f.blocks.val[b].instrs.val[i] ∨ edgeOf r = none
  charge : ∀ b (hb : b < f.blocks.val.length) i (hi : i < f.blocks.val[b].instrs.val.length),
    IsCharge f.blocks.val[b].instrs.val[i] → (ex b i).repl = some f.blocks.val[b].instrs.val[i]

namespace Emission

variable {f g : ssa.SsaFunction} {ex : Nat → Nat → Expansion} (d : Emission f g ex)
include d

theorem lenG {b : Nat} (hb : b < f.blocks.val.length) : b < g.blocks.val.length := d.length ▸ hb

theorem instrs' {b : Nat} (hb : b < f.blocks.val.length) :
    (g.blocks.val[b]'(d.lenG hb)).instrs.val =
      emitList (fun i => (ex b i).out) f.blocks.val[b].instrs.val.length :=
  d.instrs b hb _

theorem arity : g.arity = f.arity := by rw [d.header]
theorem param_types : g.param_types = f.param_types := by rw [d.header]

/-- The edge count of an expansion: one if the replacement keeps an edge. -/
theorem edgeTotal_out {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i < f.blocks.val[b].instrs.val.length) :
    edgeTotal (ex b i).out ≤ segEdgeCount f.blocks.val[b].instrs.val[i] := by
  have hfresh : edgeTotal (ex b i).fresh = 0 := by
    unfold edgeTotal segOffset
    rw [List.take_of_length_le (Nat.le_refl _)]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simp [segEdgeCount, d.freshEdge b hb i hi y hy]
  unfold Expansion.out
  rw [edgeTotal_append, hfresh]
  cases hr : (ex b i).repl with
  | none => simp [edgeTotal, segOffset]
  | some r =>
    have : edgeTotal [r] = segEdgeCount r := by simp [edgeTotal, segOffset]
    simp only [Option.toList_some, this]
    rcases d.replEdge b hb i hi r hr with e | e
    · simp [segEdgeCount, e]
    · simp [segEdgeCount, e]

theorem fresh_seg {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i < f.blocks.val[b].instrs.val.length) {r : Nat}
    (hr : r < ((ex b i).out).length) : segOffset (ex b i).out r = 0 := by
  unfold segOffset
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hj' : j < r := by simp at hj; omega
  unfold Expansion.out at hj ⊢
  simp only [List.getElem_take]
  have hjf : j < (ex b i).fresh.length := by
    by_contra hc
    cases hrep : (ex b i).repl <;> simp [Expansion.out, hrep] at hr <;> omega
  rw [List.getElem_append_left hjf]
  simp [segEdgeCount, d.freshEdge b hb i hi _ (List.getElem_mem hjf)]

/-! ### Structure -/

theorem edgeOK {t : ssa.BlockId} {args : List ssa.ValId} (e : EdgeOK f t args) : EdgeOK g t args := by
  obtain ⟨ht, hlen, hk⟩ := e
  have htg : t.val < g.blocks.val.length := d.length ▸ ht
  have hp := d.params t.val ht htg
  refine ⟨htg, by rw [hp]; exact hlen, fun k hk1 hk2 => ?_⟩
  have hk2' : k < f.blocks.val[t.val].params.val.length := by rw [← hp]; exact hk2
  obtain ⟨ha, hpp, he⟩ := hk k hk1 hk2'
  have ep : g.blocks.val[t.val].params.val[k] = f.blocks.val[t.val].params.val[k] :=
    List.getElem_of_eq (congrArg (·.val) hp) hk2
  obtain ⟨ha', ea⟩ := d.types _ ha
  obtain ⟨hp', ep'⟩ := d.types _ hpp
  refine ⟨ha', by rw [ep]; exact hp', ?_⟩
  simp only [ep]
  rw [ea, ep', he]

theorem termOK {t : ssa.SsaTerm} (e : TermOK f t) : TermOK g t := by
  cases t <;> simp only [TermOK] at e ⊢
  case Jump => exact d.edgeOK e
  case Branch =>
    obtain ⟨⟨hc, hb⟩, e1, e2⟩ := e
    obtain ⟨hc', ec⟩ := d.types _ hc
    exact ⟨⟨hc', by rw [ec]; exact hb⟩, d.edgeOK e1, d.edgeOK e2⟩
  case Switch =>
    obtain ⟨hc, hd⟩ := e
    exact ⟨fun c hc' => d.edgeOK (hc c hc'), d.edgeOK hd⟩

theorem excOK {ins : ssa.SsaInstr} (e : ExcOK f ins) : ExcOK g ins := by
  intro t ht
  obtain ⟨htf, hp⟩ := e t ht
  have htg : t.val < g.blocks.val.length := d.length ▸ htf
  exact ⟨htg, by rw [d.params t.val htf htg]; exact hp⟩

/-- Output instruction `k` of block `b` is output `r` of the expansion of source `i`. -/
theorem out_at {b : Nat} (hb : b < f.blocks.val.length) {k : Nat}
    (hk : k < (g.blocks.val[b]'(d.lenG hb)).instrs.val.length) :
    ∃ i, ∃ hi : i < f.blocks.val[b].instrs.val.length, ∃ r, ∃ hr : r < ((ex b i).out).length,
      k = (emitList (fun i => (ex b i).out) i).length + r ∧
      (g.blocks.val[b]'(d.lenG hb)).instrs.val[k] = ((ex b i).out)[r] := by
  have hgl := d.instrs' hb
  have hk' : k < (emitList (fun i => (ex b i).out) f.blocks.val[b].instrs.val.length).length := by
    rw [← hgl]; exact hk
  obtain ⟨i, hi, r, hr, rfl⟩ := emitList_decomp _ _ k hk'
  obtain ⟨_, he⟩ := emitList_at (fun i => (ex b i).out) hi hr
  exact ⟨i, hi, r, hr, rfl, by rw [← he]; exact List.getElem_of_eq hgl _⟩

/-- An output instruction is fresh (no edge) or a replacement. -/
theorem out_cases {b : Nat} (hb : b < f.blocks.val.length) {i : Nat}
    (hi : i < f.blocks.val[b].instrs.val.length) {r : Nat} (hr : r < ((ex b i).out).length) :
    (edgeOf ((ex b i).out)[r] = none ∧ r < (ex b i).fresh.length) ∨
      (r = (ex b i).fresh.length ∧ (ex b i).repl = some ((ex b i).out)[r]) := by
  by_cases hf : r < (ex b i).fresh.length
  · left
    refine ⟨?_, hf⟩
    have e : ((ex b i).out)[r]? = (ex b i).fresh[r]? := by
      simp only [Expansion.out]; exact List.getElem?_append_left hf
    rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hf] at e
    rw [Option.some.inj e]
    exact d.freshEdge b hb i hi _ (List.getElem_mem hf)
  · right
    cases hrep : (ex b i).repl with
    | none => simp [Expansion.out, hrep] at hr; omega
    | some x =>
      have hr' := hr
      simp [Expansion.out, hrep] at hr'
      refine ⟨by omega, ?_⟩
      have e : ((ex b i).out)[r]? = some x := by
        simp only [Expansion.out, hrep, Option.toList_some]
        rw [List.getElem?_append_right (by omega), show r - (ex b i).fresh.length = 0 by omega]
        rfl
      rw [List.getElem?_eq_getElem hr] at e
      rw [Option.some.inj e]

theorem struct (hs : StructOK f) : StructOK g := by
  obtain ⟨⟨h0, hids, hel, hpl, hety⟩, hblocks⟩ := hs
  have h0g : 0 < g.blocks.val.length := d.length ▸ h0
  have hp0 := d.params 0 h0 h0g
  refine ⟨⟨h0g, fun b hb => ?_, ?_, ?_, fun k hk hk' => ?_⟩, fun b hb => ⟨?_, fun k hk => ?_⟩⟩
  · rw [d.id b (d.length ▸ hb) hb]; exact hids b _
  · rw [hp0, d.arity]; exact hel
  · rw [d.param_types, d.arity]; exact hpl
  · have hk2 : k < f.blocks.val[0].params.val.length := by rwa [hp0] at hk
    have e : g.blocks.val[0].params.val[k] = f.blocks.val[0].params.val[k] :=
      List.getElem_of_eq (congrArg (·.val) hp0) hk
    obtain ⟨hvv, he⟩ := hety k hk2 (by rwa [d.param_types] at hk')
    obtain ⟨hvv', ev⟩ := d.types _ hvv
    refine ⟨by rw [e]; exact hvv', ?_⟩
    simp only [e, d.param_types]
    rw [ev]; exact he
  · rw [d.term b (d.length ▸ hb) hb]
    exact d.termOK (hblocks b (d.length ▸ hb)).1
  · have hbf : b < f.blocks.val.length := d.length ▸ hb
    obtain ⟨i, hi, r, hr, rfl, hat⟩ := d.out_at hbf hk
    rw [hat]
    rcases d.out_cases hbf hi hr with ⟨he, _⟩ | ⟨_, hrep⟩
    · intro t ht; rw [he] at ht; cases ht
    · rcases d.replEdge b hbf i hi _ hrep with e | e
      · intro t ht
        rw [e] at ht
        exact d.excOK ((hblocks b hbf).2 i hi) t ht
      · intro t ht; rw [e] at ht; cases ht

/-! ### Sizes -/

theorem slist_le : slistCount g.blocks.val ≤ slistCount f.blocks.val := by
  rw [slistCount_eq, slistCount_eq, d.length]
  refine sum_le_pointwise _ _ _ _ d.length (fun i hg hf => ?_)
  unfold blockCount
  rw [d.term i hf hg, d.instrs i hf hg]
  suffices hs : ((emitList (fun j => (ex i j).out) f.blocks.val[i].instrs.val.length).filterMap
      edgeOf).Sublist (f.blocks.val[i].instrs.val.filterMap edgeOf) by
    have := sublist_sum_le (hs.map (edgeCost f.blocks.val.length))
    omega
  suffices hgen : ∀ n, n ≤ f.blocks.val[i].instrs.val.length →
      ((emitList (fun j => (ex i j).out) n).filterMap edgeOf).Sublist
        ((f.blocks.val[i].instrs.val.take n).filterMap edgeOf) by
    have := hgen _ (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at this
  intro n
  induction n with
  | zero => intro _; simp [emitList]
  | succ n ih =>
    intro hn
    rw [emitList_succ, List.filterMap_append, List.take_add_one,
      List.getElem?_eq_getElem (show n < _ by omega), Option.toList_some, List.filterMap_append]
    refine List.Sublist.append (ih (by omega)) ?_
    unfold Expansion.out
    rw [List.filterMap_append]
    have hfr : (ex i n).fresh.filterMap edgeOf = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx; exact d.freshEdge i hf n (by omega) x hx
    rw [hfr, List.nil_append]
    cases hrep : (ex i n).repl with
    | none => simp
    | some r =>
      rcases d.replEdge i hf n (by omega) r hrep with e | e
      · simp [List.filterMap_cons, e]
      · simp [List.filterMap_cons, e]

end Emission

end BeamcProofs.Opt.Preserve
