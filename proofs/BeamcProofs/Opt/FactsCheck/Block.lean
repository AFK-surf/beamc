/-
`facts::check_function`, part 5: one executable block (`check_block_facts` / `check_block_at`)
and the callee scan (`any_accepted_callee`).
-/
import BeamcProofs.Opt.FactsCheck.Term
import BeamcProofs.Opt.FactsCheck.Edges

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.FactsCheckProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem contains_eq vidx_ok sidx_ok add1_ok cast_usize loop_ind)

/-- What `check_block_facts` answering `false` guarantees for block `blk` of function `fi`. -/
def BlockOK (p : ssa.SsaProgram) (fi : Nat) (blk : ssa.SsaBlock) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) : Prop :=
  (∀ i (hi : i < blk.instrs.val.length), InstrOK p fi blk.instrs.val[i] facts) ∧
  (bmem facts.accepted fi = true → ∃ f vals, p.functions.val[fi]? = some f ∧
    facts.vals.val[fi]? = some vals ∧ EdgesOK f defs (alloc.vec.Vec.deref vals) blk.term) ∧
  TermOK p fi blk.term facts

theorem block_loop_term (p : ssa.SsaProgram) (fi : Std.Usize) (blk : ssa.SsaBlock) (facts : opt.facts.Facts)
    (bad : opt.facts.Marks) (m : Bool) (y : ssa.SsaTerm × opt.facts.Marks × Bool)
    (h : opt.facts.check_block_facts_loop p.atom_table p.functions p.exports p.literals p.on_load p.records
      fi blk facts.vals facts.rets facts.exec facts.accepted bad m 0#usize = ok y) : y.1 = blk.term := by
  unfold opt.facts.check_block_facts_loop at h
  refine loop_ind _ (fun (z : opt.facts.Marks × Bool × Std.Usize) => blk.instrs.val.length - z.2.2.val)
    (fun _ => True) (fun y => y.1 = blk.term) ?_ _ _ trivial h
  rintro ⟨b0, m0, k0⟩ -
  constructor
  · intro y hy
    simp only [opt.facts.check_block_facts_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · simp at hy; subst hy; rfl
  · intro x' hx'
    simp only [opt.facts.check_block_facts_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨_, _, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨⟨_, _⟩, _, hx'⟩ := hx'
      simp only [uncurry_apply_pair] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨_, _, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have := add1_ok _ _ hk1
      refine ⟨trivial, ?_⟩; simp at hlt ⊢; omega
    · simp at hx'

theorem block_loop_false (p : ssa.SsaProgram) (fi : Std.Usize) (blk : ssa.SsaBlock) (facts : opt.facts.Facts)
    (bad : opt.facts.Marks) (y : ssa.SsaTerm × opt.facts.Marks × Bool)
    (h : opt.facts.check_block_facts_loop p.atom_table p.functions p.exports p.literals p.on_load p.records
      fi blk facts.vals facts.rets facts.exec facts.accepted bad false 0#usize = ok y) (hy : y.2.2 = false) :
    ∀ i (hi : i < blk.instrs.val.length), InstrOK p fi.val blk.instrs.val[i] facts := by
  unfold opt.facts.check_block_facts_loop at h
  have key := mloop _ (fun (s : opt.facts.Marks × Bool × Std.Usize) => s.2.2.val) (fun s => s.2.1)
    (fun (y : ssa.SsaTerm × opt.facts.Marks × Bool) => y.2.2) blk.instrs.val.length
    (fun j => ∀ (hj : j < blk.instrs.val.length), InstrOK p fi.val blk.instrs.val[j] facts)
    ?_ ?_ _ _ h hy
  · intro i hi; exact key.2 i (by simp) hi hi
  · rintro ⟨b0, m0, k0⟩ y hy
    simp only [opt.facts.check_block_facts_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
  · rintro ⟨b0, m0, k0⟩ s' hs
    simp only [opt.facts.check_block_facts_loop.body] at hs
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨si, hsi, hs⟩ := hs
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsi
      rw [bind_eq_ok] at hs; obtain ⟨⟨b1, bad1⟩, hb1, hs⟩ := hs
      simp only [uncurry_apply_pair] at hs
      rw [bind_eq_ok] at hs; obtain ⟨m1, hm1, hs⟩ := hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], hil, fun hm => ?_⟩
      simp only at hm ⊢
      split at hm1
      · simp at hm1; subst hm1; simp at hm
      · rename_i hb; simp at hm1 hb; subst hm1; subst hb
        exact ⟨hm, fun _ => instr_false _ _ _ _ _ _ hb1⟩
    · simp at hs

theorem block_false (p : ssa.SsaProgram) (fi : Std.Usize) (blk : ssa.SsaBlock) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_block_facts p fi blk defs facts bad = ok (false, bad')) :
    BlockOK p fi.val blk defs facts := by
  unfold opt.facts.check_block_facts at h
  rw [bind_eq_ok] at h; obtain ⟨f, hf, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨vals, hvals, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨st, bad1, marked⟩, hl, h⟩ := h
  have hst := block_loop_term _ _ _ _ _ _ _ hl
  simp only at hst; subst hst
  simp only [uncurry_apply_pair] at h
  rw [contains_eq, bind_ok] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨bad2, marked1⟩, hbm, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [bind_eq_ok] at h; obtain ⟨⟨b1, bad3⟩, ht, h⟩ := h
  simp only [uncurry_apply_pair] at h
  split at h
  · simp at h
  · rename_i hb1
    simp at h hb1; obtain ⟨rfl, rfl⟩ := h; subst hb1
    obtain ⟨hfl, rfl⟩ := vidx_ok _ _ _ hf
    obtain ⟨hvl, rfl⟩ := vidx_ok _ _ _ hvals
    split at hbm
    · rename_i hacc
      rw [bind_eq_ok] at hbm; obtain ⟨⟨b2, bad4⟩, he, hbm⟩ := hbm
      simp only [uncurry_apply_pair] at hbm
      rw [bind_eq_ok] at hbm; obtain ⟨m2, hm2, hbm⟩ := hbm
      simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
      split at hm2
      · simp at hm2
      · rename_i hb2; simp at hm2 hb2; subst hm2; subst hb2
        refine ⟨block_loop_false _ _ _ _ _ _ hl rfl, fun _ => ⟨_, _, List.getElem?_eq_getElem hfl,
          List.getElem?_eq_getElem hvl, edges_false _ _ _ _ _ _ _ he⟩, term_false _ _ _ _ _ _ ht⟩
    · rename_i hacc
      simp at hbm; obtain ⟨rfl, rfl⟩ := hbm
      exact ⟨block_loop_false _ _ _ _ _ _ hl rfl, fun e => absurd e hacc, term_false _ _ _ _ _ _ ht⟩

/-- `check_block_at`: only executable blocks are checked. -/
theorem block_at_false (p : ssa.SsaProgram) (fi b : Std.Usize) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) (bad bad' : opt.facts.Marks)
    (h : opt.facts.check_block_at p fi b defs facts bad = ok (false, bad')) :
    ∀ e, facts.exec.val[fi.val]? = some e → bmem e b.val = true →
      ∀ f, p.functions.val[fi.val]? = some f → ∀ blk, f.blocks.val[b.val]? = some blk →
        BlockOK p fi.val blk defs facts := by
  intro e he hb f hf blk hblk
  unfold opt.facts.check_block_at at h
  rw [bind_eq_ok] at h; obtain ⟨bs, hbs, h⟩ := h
  obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hbs
  rw [List.getElem?_eq_getElem hl] at he; cases he
  rw [contains_eq, bind_ok, InterfProofs.iteT hb] at h
  rw [bind_eq_ok] at h; obtain ⟨sf, hsf, h⟩ := h
  obtain ⟨hl2, rfl⟩ := vidx_ok _ _ _ hsf
  rw [List.getElem?_eq_getElem hl2] at hf; cases hf
  rw [bind_eq_ok] at h; obtain ⟨sb, hsb, h⟩ := h
  obtain ⟨hl3, rfl⟩ := vidx_ok _ _ _ hsb
  rw [List.getElem?_eq_getElem hl3] at hblk; cases hblk
  exact block_false _ _ _ _ _ _ _ h

/-! ## `any_accepted_callee` -/

/-- No direct call or tail call of `blk` targets an accepted function of the program. -/
def NoAcceptedCall (p : ssa.SsaProgram) (facts : opt.facts.Facts) (blk : ssa.SsaBlock) : Prop :=
  (∀ i (hi : i < blk.instrs.val.length) dsts callee args x, blk.instrs.val[i] = .CallDirect dsts callee args x →
    callee.val < p.functions.val.length → bmem facts.accepted callee.val = false) ∧
  (∀ callee args, blk.term = .TailCallDirect callee args →
    callee.val < p.functions.val.length → bmem facts.accepted callee.val = false)

theorem accepted_callee_false (p : ssa.SsaProgram) (facts : opt.facts.Facts) (c : ssa.FuncId)
    (h : opt.facts.accepted_callee p facts (UScalar.cast .Usize c) = ok false) :
    c.val < p.functions.val.length → bmem facts.accepted c.val = false := by
  intro hc
  unfold opt.facts.accepted_callee at h
  rw [InterfProofs.iteT (by simpa using hc), contains_eq] at h
  simpa using h

theorem block_calls_false (p : ssa.SsaProgram) (blk : ssa.SsaBlock) (facts : opt.facts.Facts)
    (h : opt.facts.block_calls_accepted p blk facts = ok false) : NoAcceptedCall p facts blk := by
  unfold opt.facts.block_calls_accepted at h
  rw [bind_eq_ok] at h; obtain ⟨⟨st, found⟩, hl, h⟩ := h
  simp only [uncurry_apply_pair] at h
  unfold opt.facts.block_calls_accepted_loop at hl
  -- the loop: its term is `blk.term`, and `found = false` means no call matched
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => blk.instrs.val.length - z.2.val)
    (fun z => z.1 = false → ∀ i (hi : i < blk.instrs.val.length), i < z.2.val →
      opt.facts.instr_calls_accepted p facts blk.instrs.val[i] = ok false)
    (fun y => y.1 = blk.term ∧ (y.2 = false → ∀ i (hi : i < blk.instrs.val.length),
      opt.facts.instr_calls_accepted p facts blk.instrs.val[i] = ok false))
    ?_ _ _ (fun _ i _ hi => by simp at hi) hl
  · obtain ⟨hst, hfound⟩ := key
    simp only at hst hfound; subst hst
    have hcalls : found = false := by
      split at h <;> try (simp at h; exact h)
      simp only [lift, bind_ok] at h
      rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
      split at h
      · simp at h
      · simp at h; exact h
    refine ⟨fun i hi dsts callee args x e hc => ?_, fun callee args e hc => ?_⟩
    · have := hfound hcalls i hi
      rw [e] at this
      unfold opt.facts.instr_calls_accepted at this
      simp only [lift, bind_ok] at this
      exact accepted_callee_false _ _ _ this hc
    · rw [e] at h
      simp only [lift, bind_ok] at h
      rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
      split at h
      · simp at h
      · rename_i hbf; simp at hbf; subst hbf
        exact accepted_callee_false _ _ _ hb hc
  rintro ⟨f0, k0⟩ hi
  simp only at hi
  constructor
  · intro y hy
    simp only [opt.facts.block_calls_accepted_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      exact ⟨rfl, fun e i hi' => hi e i hi' (by simp at hge; omega)⟩
  · intro x' hx'
    simp only [opt.facts.block_calls_accepted_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨si, hsi, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsi
      rw [bind_eq_ok] at hx'; obtain ⟨b, hb, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨f1, hf1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun e i hi' hik => ?_, by simp; omega⟩
      simp only at e hik
      split at hf1
      · simp at hf1; subst hf1; simp at e
      · rename_i hbf; simp at hf1 hbf; subst hf1; subst hbf
        by_cases ei : i = k0.val
        · subst ei; exact hb
        · exact hi e i hi' (by omega)
    · simp at hx'

theorem any_callee_false (p : ssa.SsaProgram) (fi : Std.Usize) (facts : opt.facts.Facts)
    (h : opt.facts.any_accepted_callee p fi facts = ok false) :
    ∃ f, p.functions.val[fi.val]? = some f ∧
      ∀ b (hb : b < f.blocks.val.length), NoAcceptedCall p facts f.blocks.val[b] := by
  unfold opt.facts.any_accepted_callee at h
  rw [bind_eq_ok] at h; obtain ⟨f, hf, h⟩ := h
  obtain ⟨hfl, rfl⟩ := vidx_ok _ _ _ hf
  refine ⟨_, List.getElem?_eq_getElem hfl, ?_⟩
  unfold opt.facts.any_accepted_callee_loop at h
  have key := mloop _ (fun (s : Bool × Std.Usize) => s.2.val) (fun s => s.1)
    (fun (y : Bool) => y) (p.functions.val[fi.val]).blocks.val.length
    (fun j => ∀ (hj : j < (p.functions.val[fi.val]).blocks.val.length),
      NoAcceptedCall p facts (p.functions.val[fi.val]).blocks.val[j])
    ?_ ?_ _ _ h rfl
  · intro b hb; exact key.2 b (by simp) hb hb
  · rintro ⟨f0, k0⟩ y hy
    simp only [opt.facts.any_accepted_callee_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
  · rintro ⟨f0, k0⟩ s' hs
    simp only [opt.facts.any_accepted_callee_loop.body] at hs
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨sf, hsf, hs⟩ := hs
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hsf
      rw [bind_eq_ok] at hs; obtain ⟨sb, hsb, hs⟩ := hs
      obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hsb
      rw [bind_eq_ok] at hs; obtain ⟨b1, hb1, hs⟩ := hs
      rw [bind_eq_ok] at hs; obtain ⟨f1, hf1, hs⟩ := hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], hbl, fun hm => ?_⟩
      simp only at hm ⊢
      split at hf1
      · simp at hf1; subst hf1; simp at hm
      · rename_i hbf; simp at hf1 hbf; subst hf1; subst hbf
        exact ⟨hm, fun _ => block_calls_false _ _ _ hb1⟩
    · simp at hs

end BeamcCore.Opt.FactsCheckProofs
