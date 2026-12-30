import BeamcProofs.Opt.Preserve.TcoShape
import BeamcProofs.Opt.Preserve.MergeShape
/-
  The reduction ranking of a transforming `opt.tco.tco` run, and the structural facts of its
  output (`tco_shape`).

  The input ranking is renormalised to dense ranks: block `b` gets one plus the number of
  ranked blocks below it, the trampoline gets `0`. When the old entry charges before any
  edge (`charges`), rewritten self tail calls jump to it uncharged, so it is left out of the
  ranking and placed above everything (`n`); its own outgoing edges are all charged.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Extracted (TailRewrite EntryCharges)
open BeamcProofs.Opt.Extracted.TcoConcrete (TcoConcreteEdit)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions instructionCount)

/-! ### Dense ranks -/

/-- The ranked input blocks: all, or all but the old entry when it charges first. -/
def tcoS (n : Nat) (ch : Bool) : List Nat := (List.range n).filter (fun y => !(ch && y == 0))

def posv (pos : List Std.U32) (x : Nat) : Nat := (pos.getD x 0#u32).val

def rankS (pos : List Std.U32) (n : Nat) (ch : Bool) (b : Nat) : Nat :=
  (tcoS n ch).countP (fun y => decide (posv pos y < posv pos b))

/-- The renormalised position of output block `j`. -/
def tcoVal (pos : List Std.U32) (n : Nat) (ch : Bool) (j : Nat) : Nat :=
  if j = 0 then 0 else if ch && j == n then n else rankS pos n ch (tcoInv n j) + 1

def u32Of (v : Nat) : Std.U32 :=
  UScalar.ofNatCore (v % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem u32Of_val {v : Nat} (h : v < 2 ^ 32) : (u32Of v).val = v := by
  unfold u32Of
  rw [UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt h

def tcoPos (pos : List Std.U32) (n : Nat) (ch : Bool) : List Std.U32 :=
  (List.range (n + 1)).map (fun j => u32Of (tcoVal pos n ch j))

theorem countP_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → (∃ a ∈ l, q a = true ∧ p a = false) →
      l.countP p < l.countP q
  | [], _, ⟨a, ha, _⟩ => by cases ha
  | x :: l, hpq, ⟨a, ha, hqa, hpa⟩ => by
    simp only [List.countP_cons]
    have hle : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun y hy hp => hpq y (List.mem_cons_of_mem _ hy) hp)
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp [hqa, hpa]; omega
    · have := countP_lt (l := l) (fun y hy hp => hpq y (List.mem_cons_of_mem _ hy) hp) ⟨a, ha', hqa, hpa⟩
      have hx := hpq x (List.mem_cons_self ..)
      split_ifs <;> simp_all <;> omega

theorem mem_tcoS {n : Nat} {ch : Bool} {b : Nat} : b ∈ tcoS n ch ↔ b < n ∧ ¬ (ch = true ∧ b = 0) := by
  simp only [tcoS, List.mem_filter, List.mem_range]
  cases ch <;> simp

theorem rankS_lt {pos : List Std.U32} {n : Nat} {ch : Bool} {b t : Nat} (hb : b ∈ tcoS n ch)
    (h : posv pos b < posv pos t) : rankS pos n ch b < rankS pos n ch t := by
  unfold rankS
  refine countP_lt (fun y _ hy => ?_) ⟨b, hb, by simpa using h, by simp⟩
  simp only [decide_eq_true_eq] at hy ⊢
  omega

theorem rankS_bound {pos : List Std.U32} {n : Nat} {ch : Bool} {b : Nat} (hb : b ∈ tcoS n ch) :
    rankS pos n ch b + 1 + (if ch then 1 else 0) ≤ n := by
  have h1 : rankS pos n ch b < (tcoS n ch).length := by
    unfold rankS
    rw [← List.countP_true]
    exact countP_lt (fun _ _ _ => rfl) ⟨b, hb, rfl, by simp⟩
  have h2 : (tcoS n ch).length + (if ch then 1 else 0) ≤ n := by
    unfold tcoS
    cases ch
    · simp
    · have hn : 0 < n := (mem_tcoS.mp hb).1.trans_le' (Nat.zero_le _)
      rw [← List.countP_eq_length_filter]
      have := countP_lt (l := List.range n) (p := fun y => !(true && y == 0)) (q := fun _ => true)
        (fun _ _ _ => rfl) ⟨0, List.mem_range.mpr hn, rfl, by simp⟩
      rw [List.countP_true, List.length_range] at this
      simp only [ite_true]
      omega
  omega

theorem tcoVal_idx {pos : List Std.U32} {n : Nat} {ch : Bool} {b : Nat} (hb : b < n) :
    tcoVal pos n ch (tcoIdx n b) = if ch = true ∧ b = 0 then n else rankS pos n ch b + 1 := by
  unfold tcoVal tcoIdx tcoInv
  by_cases hb0 : b = 0
  · subst hb0; cases ch <;> simp <;> omega
  · have hbn : b ≠ n := by omega
    simp [hb0, hbn]

theorem tcoVal_le {pos : List Std.U32} {n : Nat} {ch : Bool} {j : Nat} (hj : j < n + 1) :
    tcoVal pos n ch j ≤ n := by
  unfold tcoVal
  split
  · omega
  · split
    · omega
    · rename_i hj0 hjn
      have hin : tcoInv n j ∈ tcoS n ch := by
        rw [mem_tcoS]; unfold tcoInv
        by_cases e : j = n
        · subst e; simp at hjn; simp [hjn]; omega
        · simp [e]; omega
      have := rankS_bound (pos := pos) hin
      omega

/-- The order between two kept blocks. -/
theorem tcoVal_lt {pos : List Std.U32} {n : Nat} {ch : Bool} {b t : Nat} (hb : b < n) (ht : t < n)
    (hbS : ¬ (ch = true ∧ b = 0)) (h : posv pos b < posv pos t) :
    tcoVal pos n ch (tcoIdx n b) < tcoVal pos n ch (tcoIdx n t) := by
  rw [tcoVal_idx hb, tcoVal_idx ht, if_neg hbS]
  have hbm : b ∈ tcoS n ch := mem_tcoS.mpr ⟨hb, hbS⟩
  by_cases htS : ch = true ∧ t = 0
  · rw [if_pos htS]
    have hb' := rankS_bound (pos := pos) hbm
    rw [if_pos htS.1] at hb'
    omega
  · rw [if_neg htS]
    have := rankS_lt (pos := pos) hbm h
    omega

theorem tcoVal_header {pos : List Std.U32} {n : Nat} {b : Nat} (hb : b < n) (hb0 : b ≠ 0) :
    tcoVal pos n true (tcoIdx n b) < tcoVal pos n true n := by
  rw [tcoVal_idx hb, if_neg (by simp [hb0])]
  have := rankS_bound (pos := pos) (ch := true) (mem_tcoS.mpr ⟨hb, by simp [hb0]⟩)
  have hn0 : n ≠ 0 := by omega
  simp only [ite_true] at this
  unfold tcoVal; simp [hn0]; omega

theorem tcoVal_tramp {pos : List Std.U32} {n : Nat} {ch : Bool} (hn : 0 < n) :
    tcoVal pos n ch 0 < tcoVal pos n ch n := by
  have hn0 : n ≠ 0 := by omega
  unfold tcoVal; cases ch <;> simp [hn0] <;> omega

/-! ### The ranking of the output -/

variable {p q : ssa.SsaProgram} {fi : Usize}

theorem tcoPos_at {pos : List Std.U32} {n : Nat} {ch : Bool} {j : Nat} (hj : j < n + 1)
    (hn : n + 1 < 2 ^ 32) :
    ∃ h : j < (tcoPos pos n ch).length, ((tcoPos pos n ch)[j]'h).val = tcoVal pos n ch j := by
  refine ⟨by simp [tcoPos]; omega, ?_⟩
  simp only [tcoPos, List.getElem_map, List.getElem_range]
  exact u32Of_val (by have := tcoVal_le (pos := pos) (ch := ch) hj; omega)

theorem tco_posCert (edit : TcoConcreteEdit p q fi) (hs : StructOK edit.original)
    {pos : List Std.U32} (hp : PosCert edit.original pos) (hn : edit.original.blocks.val.length + 1 < 2 ^ 32) :
    PosCert edit.rewritten (tcoPos pos edit.original.blocks.val.length edit.charges) := by
  have hlenG := tco_len edit
  obtain ⟨hg0, htramp⟩ := tco_trampoline edit
  have h0 : 0 < edit.original.blocks.val.length := hs.1.1
  set n := edit.original.blocks.val.length with hnDef
  set ch := edit.charges with hchDef
  have posvAt : ∀ x (hx : x < pos.length), posv pos x = (pos[x]'hx).val := fun x hx => getD_val hx
  intro j hj
  obtain ⟨hpj, hpjv⟩ := tcoPos_at (pos := pos) (ch := ch) (show j < n + 1 by omega) hn
  refine ⟨hpj, ?_, ?_⟩
  · rw [hpjv]
    have := tcoVal_le (pos := pos) (ch := ch) (show j < n + 1 by omega)
    have : U32.max = 4294967295 := by scalar_tac
    omega
  -- the order on listed targets, from values
  have ordOf : ∀ (s : List U32), (∀ t ∈ s, t.val < n + 1 → tcoVal pos n ch j < tcoVal pos n ch t.val) →
      ∀ t ∈ s, t.val < edit.rewritten.blocks.val.length →
        ∃ ht : t.val < (tcoPos pos n ch).length, ((tcoPos pos n ch)[j]'hpj).val <
          ((tcoPos pos n ch)[t.val]'ht).val := by
    intro s hs' t ht htn
    obtain ⟨htp, htv⟩ := tcoPos_at (pos := pos) (ch := ch) (show t.val < n + 1 by omega) hn
    exact ⟨htp, by rw [hpjv, htv]; exact hs' t ht (by omega)⟩
  by_cases hj0 : j = 0
  · -- the trampoline
    subst hj0
    refine ⟨[edit.header], ?_, ordOf _ (fun t ht _ => ?_)⟩
    · refine ⟨0, Nat.zero_le _, fun hr => ?_, fun j hj => ?_, fun _ t ht => ?_⟩
      · simp only [htramp] at hr; simp [alloc.vec.Vec.new] at hr
      · simp only [htramp] at hj; simp [alloc.vec.Vec.new] at hj
      · simp only [htramp, termTargets, List.mem_singleton] at ht; simp [ht]
    · simp at ht; subst ht
      rw [edit.headerVal]
      exact tcoVal_tramp h0
  obtain ⟨e, hbn⟩ := tcoIdx_inv (n := n) (j := j) (by omega) (by omega)
  generalize hbDef : tcoInv n j = b at e hbn
  subst e
  obtain ⟨hj', -, -, ⟨pre, hins, hplen, hpre⟩, hterm⟩ := tco_block edit hbn
  obtain ⟨hpb, _, s, ⟨first, hfirst, hcharge, hedges, htermS⟩, hord⟩ := hp b hbn
  set blk := edit.rewritten.blocks.val[tcoIdx n b]'hj' with hblk
  have hpreAt : ∀ k (hk : k < (edit.original.blocks.val[b]'hbn).instrs.val.length) (hk' : k < blk.instrs.val.length),
      ssa.verify.set_instr_edge ((edit.original.blocks.val[b]'hbn).instrs.val[k]'hk) edit.map.deref =
        ok (blk.instrs.val[k]'hk') := by
    intro k hk hk'
    have e2 : blk.instrs.val[k]'hk' = pre[k]'(by omega) := by
      simp only [hins, List.getElem_append_left (show k < pre.length by omega)]
    rw [e2]; exact hpre k hk (by omega)
  have hglen : blk.instrs.val.length = pre.length +
      (tailExtra edit.original.id edit.fits ch (edit.original.blocks.val[b]'hbn).term).length := by
    simp only [hins, List.length_append]; rfl
  -- instructions after the input's are the appended charge
  have hextra : ∀ k (hk : k < blk.instrs.val.length), pre.length ≤ k →
      blk.instrs.val[k]'hk ∈ tailExtra edit.original.id edit.fits ch (edit.original.blocks.val[b]'hbn).term := by
    intro k hk hpk
    have e2 : blk.instrs.val[k]'hk =
        (tailExtra edit.original.id edit.fits ch (edit.original.blocks.val[b]'hbn).term)[k - pre.length]'(by omega) := by
      simp only [hins, List.getElem_append_right hpk]; rfl
    rw [e2]; exact List.getElem_mem _
  -- no-edge input instructions are unchanged
  have hsame : ∀ k (hk : k < (edit.original.blocks.val[b]'hbn).instrs.val.length) (hk' : k < blk.instrs.val.length),
      edgeOf ((edit.original.blocks.val[b]'hbn).instrs.val[k]'hk) = none →
      blk.instrs.val[k]'hk' = (edit.original.blocks.val[b]'hbn).instrs.val[k]'hk :=
    fun k hk hk' hn' => ((set_edge_facts (hpreAt k hk hk')).2.1 hn')
  have hchargeEdge : ∀ ins, IsCharge ins → edgeOf ins = none := by
    rintro ins ⟨c, rfl, _⟩; rfl
  by_cases hA : ch = true ∧ b = 0
  · -- the old entry, charging before any edge
    obtain ⟨hcht, rfl⟩ := hA
    obtain ⟨k, hk, hkc, hkbefore⟩ := edit.chargesOk hcht
    have hentry : edit.original.blocks.val[0]'hbn = edit.origEntry :=
      (List.getElem?_eq_some_iff.mp edit.origEntryAt).2
    have hk0 : k < (edit.original.blocks.val[0]'hbn).instrs.val.length := by rw [hentry]; exact hk
    have hkc0 : IsCharge ((edit.original.blocks.val[0]'hbn).instrs.val[k]'hk0) := by
      simp only [hentry]; exact hkc
    have hbefore0 : ∀ i (hi : i < (edit.original.blocks.val[0]'hbn).instrs.val.length), i < k →
        edgeOf ((edit.original.blocks.val[0]'hbn).instrs.val[i]'hi) = none := by
      intro i hi hik
      have := hkbefore i (by rw [← hentry]; exact hi) hik
      simp only [← hentry] at this; exact this
    refine ⟨[], ⟨k, by omega, fun hr => ?_, fun i hi hik t' he' => ?_, fun heq => absurd heq (by omega)⟩,
      fun t ht => by cases ht⟩
    · rw [hsame k hk0 hr (hchargeEdge _ hkc0)]; exact hkc0
    · have hi0 : i < (edit.original.blocks.val[0]'hbn).instrs.val.length := by omega
      obtain ⟨t, hfe, _⟩ := tco_instr_edge edit (hpreAt i hi0 hi) he'
      rcases Nat.lt_or_eq_of_le hik with hlt | rfl
      · rw [hbefore0 i hi0 hlt] at hfe; cases hfe
      · rw [hchargeEdge _ hkc0] at hfe; cases hfe
  -- every other kept block
  refine ⟨s.filterMap (fun t => edit.map.deref.val[t.val]?) ++
      (if selfTail edit.original.id edit.fits (edit.original.blocks.val[b]'hbn).term && ch then [edit.header] else []),
    ⟨first, by omega, fun hr => ?_, fun i hi hif t' he' => ?_, fun heq t' ht' => ?_⟩, ordOf _ (fun t' ht' _ => ?_)⟩
  · -- the charge at `first`
    by_cases hf : first < (edit.original.blocks.val[b]'hbn).instrs.val.length
    · rw [hsame first hf hr (hchargeEdge _ (hcharge hf))]; exact hcharge hf
    · have hmem := hextra first hr (by omega)
      unfold tailExtra at hmem
      split at hmem
      · simp at hmem; rw [hmem]; exact ⟨1#u32, rfl, by simp⟩
      · cases hmem
  · -- edges before `first`
    by_cases hif' : i < (edit.original.blocks.val[b]'hbn).instrs.val.length
    · obtain ⟨t, hfe, hid⟩ := tco_instr_edge edit (hpreAt i hif' hi) he'
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨t, hedges i hif' hif t hfe, hid⟩)
    · have := tailExtra_edge (hextra i hi (by omega))
      rw [this] at he'; cases he'
  · -- terminator targets when nothing charges
    have hext : tailExtra edit.original.id edit.fits ch (edit.original.blocks.val[b]'hbn).term = [] := by
      have : (tailExtra edit.original.id edit.fits ch (edit.original.blocks.val[b]'hbn).term).length = 0 := by omega
      exact List.length_eq_zero_iff.mp this
    have hfeq : first = (edit.original.blocks.val[b]'hbn).instrs.val.length := by omega
    rcases hterm with ⟨args, hft, hfit, hgt⟩ | ⟨hns, hrun⟩
    · have hst : selfTail edit.original.id edit.fits (edit.original.blocks.val[b]'hbn).term = true := by
        rw [hft]; simp [selfTail, hfit]
      have hcht : ch = true := by
        by_contra hne
        have hcf : ch = false := by simpa using hne
        unfold tailExtra at hext
        rw [hst, hcf] at hext
        simp at hext
      rw [hgt] at ht'
      simp only [termTargets, List.mem_singleton] at ht'
      subst ht'
      exact List.mem_append_right _ (by simp [hst, hcht])
    · obtain ⟨y, hy, hid⟩ := (remap_term_facts hrun).2.1 t' ht'
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨y, htermS hfeq y hy, hid⟩)
  · -- the order
    rcases List.mem_append.mp ht' with ht' | ht'
    · obtain ⟨t, hts, hid⟩ := List.mem_filterMap.mp ht'
      have htn := tco_mapped_lt edit hid
      have hv := tco_map_at edit htn hid
      obtain ⟨htp, hlt⟩ := hord t hts htn
      rw [hv]
      exact tcoVal_lt hbn htn hA (by rw [posvAt _ hpb, posvAt _ htp]; exact hlt)
    · split at ht'
      · rename_i hcond
        simp at ht'; subst ht'
        simp only [Bool.and_eq_true] at hcond
        have hb0 : b ≠ 0 := fun e => hA ⟨hcond.2, e⟩
        rw [edit.headerVal, ← hchDef] at *
        rw [hcond.2]
        exact tcoVal_header hbn hb0
      · cases ht'

/-! ### Everything but dominance -/

/-- **The structural half of `opt.tco.tco` preserving `VerifiedFacts`.** -/
theorem tco_shape (edit : TcoConcreteEdit p q fi) (h : VerifiedFacts edit.original)
    (rows : RowsFit edit.original.blocks.val) (size : SizeOK edit.rewritten) :
    StructOK edit.rewritten ∧ edit.rewritten.blocks.val.length < 2 ^ 32 ∧
      (∃ pos, PosCert edit.rewritten pos) ∧ RowsFit edit.rewritten.blocks.val ∧
      (∃ G', ssa.verify.build_segments edit.rewritten = ok G') ∧
      (edit.rewritten.blocks.val.flatMap verifierBlockDefinitions).Nodup ∧
      (∀ v ∈ edit.rewritten.blocks.val.flatMap verifierBlockDefinitions,
        v.val < edit.rewritten.val_types.val.length) := by
  obtain ⟨rowsG, slistG, hnbG, htotG⟩ := size
  have hlenG := tco_len edit
  have hNG := length_le_rows edit.rewritten.blocks.val
  have rowsN : (edit.rewritten.blocks.val.map fun blk => blk.instrs.val.length + 1).sum < 2 ^ 32 := rowsG
  have hlt32 : edit.rewritten.blocks.val.length < 2 ^ 32 := by omega
  have h0 : 0 < edit.original.blocks.val.length := h.struct.1.1
  obtain ⟨G, defs, runF, hcol, _, _⟩ := h.dom
  have small := build_segments_small runF
  refine ⟨tco_struct edit h.struct, hlt32, ?_, rowsG, ?_, ?_⟩
  · obtain ⟨pos, hp⟩ := h.reds
    exact ⟨_, tco_posCert edit h.struct hp (by omega)⟩
  · refine build_segments_exists rowsG hnbG htotG (fun j hj => ?_) slistG
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨_, htramp⟩ := tco_trampoline edit
      simp only [htramp, termTargets, List.length_singleton]
      have : (1 : Nat) ≤ 4294967295 := by omega
      have : 4294967295 ≤ Usize.max := by scalar_tac
      omega
    · obtain ⟨e, hbn⟩ := tcoIdx_inv (n := edit.original.blocks.val.length) (j := j) (by omega) (by omega)
      generalize tcoInv edit.original.blocks.val.length j = b at e hbn
      subst e
      obtain ⟨_, -, -, -, hterm⟩ := tco_block edit hbn
      rcases hterm with ⟨args, _, _, hgt⟩ | ⟨_, hrun⟩
      · rw [hgt]; simp only [termTargets, List.length_singleton]
        have : 4294967295 ≤ Usize.max := by scalar_tac
        omega
      · rw [remap_targets_length hrun]; exact small b hbn
  · have fitsF : instructionCount edit.original.blocks.val < 2 ^ 32 := so_instr_sum_lt rows
    obtain ⟨distinct, inRange⟩ := FullPassSound.Gvn.collect_defs_layout
      (FullPassSound.Gvn.verifier_definition_nodes_fit runF fitsF) hcol
    have hperm := tco_defs_perm edit h0
    refine ⟨hperm.nodup_iff.mpr ?_, fun v hv => ?_⟩
    · rw [List.nodup_append]
      refine ⟨edit.paramsNodup, distinct, fun a ha b hb hab => ?_⟩
      have h1 := edit.paramsFresh a ha
      have h2 := inRange b hb
      subst hab; omega
    · rcases List.mem_append.mp (hperm.subset hv) with hv | hv
      · -- a fresh parameter: typed like the entry parameter it replaces
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        have hentry : edit.original.blocks.val[0]'h0 = edit.origEntry :=
          (List.getElem?_eq_some_iff.mp edit.origEntryAt).2
        have hk2 : k < edit.origEntry.params.val.length := by rw [← edit.paramsLen]; exact hk
        have hwmem : edit.origEntry.params.val[k]'hk2 ∈
            edit.original.blocks.val.flatMap verifierBlockDefinitions := by
          refine List.mem_flatMap.mpr ⟨edit.origEntry, by rw [← hentry]; exact List.getElem_mem _, ?_⟩
          exact List.mem_append_left _ (List.getElem_mem _)
        have hw := inRange _ hwmem
        have := (edit.npTypes k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hk2) hw).trans
          (List.getElem?_eq_getElem hw)
        exact (List.getElem?_eq_some_iff.mp this).1
      · exact lt_of_lt_of_le (inRange v hv) edit.vtLenLe

end BeamcProofs.Opt.Preserve
