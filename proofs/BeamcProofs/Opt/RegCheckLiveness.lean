/-
`beamc_core::opt::regcheck`: the two checks that close the gap left by
`check_interference_sound` (which holds relative to the given block live-in sets), proved on
the Aeneas extraction in `BeamcCore/Opt/Funs.lean`:

* `liveness_is_postfix_sound`: if `validate_function`'s `liveness_is_postfix` check passes,
  the live-in sets it hands to `check_interference` are a post-fixpoint of the block
  transfer `block_live_in` on every reachable block: `block_live_in f b live_in ⊆ live_in[b]`.
  (`liveness` stops after `n + 2` rounds; the check rejects the function if it had not
  converged.)
* `missing_location_sound`: if `missing_location` answers `false`, every value defined
  (`def_sites`) in a reachable block (`rpo_index[b] ≠ NONE`) has a location
  (`loc[v] ≠ LOC_NONE`).
-/
import BeamcProofs.Opt.FactsCheck.Base

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.LivenessProofs
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bind_eq_ok bmem bmem_eq bit bit_and bit_not bit_zero wordAt contains_eq
  vidx_ok sidx_ok add1_ok cast_usize loop_ind mod64_lt)
open BeamcCore.Opt.FactsCheckProofs (mloop)

/-! ## `BitSet::is_subset` -/

theorem is_subset_true (a b : opt.util.BitSet) (h : opt.util.BitSet.is_subset a b = ok true) :
    ∀ j, bmem a j = true → bmem b j = true := by
  unfold opt.util.BitSet.is_subset opt.util.BitSet.is_subset_loop at h
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => a.words.val.length - z.2.val)
    (fun z => z.1 = true → ∀ q (hq : q < a.words.val.length), q < z.2.val → ∀ j, j < 64 →
      bit a.words.val[q] j = true → bit (wordAt b.words.val q) j = true)
    (fun y => y = true → ∀ q (hq : q < a.words.val.length), ∀ j, j < 64 →
      bit a.words.val[q] j = true → bit (wordAt b.words.val q) j = true)
    ?_ _ _ (fun _ q _ hq => by simp at hq) h rfl
  · intro j hj
    rw [bmem_eq] at hj ⊢
    by_cases hq : j / 64 < a.words.val.length
    · have e : wordAt a.words.val (j / 64) = a.words.val[j / 64] := by
        simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      rw [e] at hj
      exact key (j / 64) hq (j % 64) (mod64_lt j) hj
    · have e : wordAt a.words.val (j / 64) = 0#u64 := by
        simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : a.words.val.length ≤ j / 64)]
      rw [e, bit_zero] at hj; simp at hj
  rintro ⟨ok1, w⟩ hi
  simp only at hi
  constructor
  · intro y hy
    simp only [opt.util.BitSet.is_subset_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro e q hq; exact hi e q hq (by simp at hge; omega)
  · intro x' hx'
    simp only [opt.util.BitSet.is_subset_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨o, ho, hx'⟩ := hx'
      have ho' : o = wordAt b.words.val w.val := by
        split at ho
        · obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ ho
          simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
        · rename_i hge; simp at ho hge; subst ho
          simp [wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [bind_eq_ok] at hx'; obtain ⟨x, hx, hx'⟩ := hx'
      obtain ⟨hwl, rfl⟩ := vidx_ok _ _ _ hx
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ok2, hok2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨w1, hw1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hw1v := add1_ok _ _ hw1
      refine ⟨fun e q hq hqw j hj hb => ?_, by simp; omega⟩
      simp only at e hqw
      split at hok2
      · simp at hok2; subst hok2; simp at e
      · rename_i hz; simp at hok2 hz; subst hok2
        by_cases eq : q = w.val
        · subst eq
          have h3 : bit (a.words.val[w.val] &&& ~~~o) j = false := by
            simp only [bit, UScalar.val_and]; rw [hz]; simp
          rw [bit_and, bit_not _ _ hj, hb] at h3; simp at h3; rw [← ho']; exact h3
        · exact hi e q hq (by omega) j hj hb
    · simp at hx'

/-! ## `liveness_is_postfix` -/

/-- `block_live_in f b live_in ⊆ live_in[b]`. -/
def PostFix (f : ssa.SsaFunction) (live_in : Slice opt.util.BitSet) (b : Std.Usize) : Prop :=
  ∃ li, opt.regcheck.block_live_in f b live_in = ok li ∧ ∃ hb : b.val < live_in.val.length,
    ∀ j, bmem li j = true → bmem live_in.val[b.val] j = true

theorem block_is_postfix_true (f : ssa.SsaFunction) (b : Std.Usize) (live_in : Slice opt.util.BitSet)
    (h : opt.regcheck.block_is_postfix f b live_in = ok true) : PostFix f live_in b := by
  unfold opt.regcheck.block_is_postfix at h
  rw [bind_eq_ok] at h; obtain ⟨li, hli, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨bs, hbs, h⟩ := h
  obtain ⟨hb, rfl⟩ := sidx_ok _ _ _ hbs
  exact ⟨li, hli, hb, is_subset_true _ _ h⟩

/-- **Liveness post-fixpoint.** If `validate_function`'s convergence check passes, every
reachable block's transfer is contained in its live-in set. -/
theorem liveness_is_postfix_sound (f : ssa.SsaFunction) (live_in : Slice opt.util.BitSet) (rpo : Slice Std.U32)
    (h : opt.regcheck.liveness_is_postfix f live_in rpo = ok true) :
    ∀ r (hr : r < rpo.val.length), PostFix f live_in (UScalar.cast .Usize rpo.val[r]) := by
  unfold opt.regcheck.liveness_is_postfix opt.regcheck.liveness_is_postfix_loop at h
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => rpo.val.length - z.2.val)
    (fun z => z.1 = true → ∀ r (hr : r < rpo.val.length), r < z.2.val →
      PostFix f live_in (UScalar.cast .Usize rpo.val[r]))
    (fun y => y = true → ∀ r (hr : r < rpo.val.length), PostFix f live_in (UScalar.cast .Usize rpo.val[r]))
    ?_ _ _ (fun _ r _ hr => by simp at hr) h rfl
  · exact key
  rintro ⟨ok1, k⟩ hi
  simp only at hi
  constructor
  · intro y hy
    simp only [opt.regcheck.liveness_is_postfix_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      intro e r hr; exact hi e r hr (by simp at hge; omega)
  · intro x' hx'
    simp only [opt.regcheck.liveness_is_postfix_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨x, hx, hx'⟩ := hx'
      obtain ⟨hkl, rfl⟩ := sidx_ok _ _ _ hx
      simp only [lift, bind_ok] at hx'
      rw [bind_eq_ok] at hx'; obtain ⟨b, hb, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨ok2, hok2, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨fun e r hr hrk => ?_, by simp; omega⟩
      simp only at e hrk
      split at hok2
      · rename_i hbt; simp at hok2; subst hok2
        by_cases er : r = k.val
        · subst er; exact block_is_postfix_true _ _ _ (hbt ▸ hb)
        · exact hi e r hr (by omega)
      · simp at hok2; subst hok2; simp at e
    · simp at hx'

/-! ## `missing_location` -/

/-- The block a `def_sites` entry defines its value in. -/
def defBlock : opt.cfg.DefSite → Option Nat
  | .Param b _ => some b.val
  | .Instr b _ => some b.val
  | _ => none

theorem def_block_eq (d : opt.cfg.DefSite) (x : Std.Usize) (h : opt.regcheck.def_block d = ok x) :
    defBlock d = some x.val ∨ (defBlock d = none ∧ x = core.num.Usize.MAX) := by
  unfold opt.regcheck.def_block at h
  split at h <;> simp at h <;> subst h
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl (by simp [defBlock])
  · exact Or.inl (by simp [defBlock])
  · exact Or.inr ⟨rfl, rfl⟩

/-- **No defined value without a location.** -/
theorem missing_location_sound (nv : Std.Usize) (defs : Slice opt.cfg.DefSite) (rpo_index loc : Slice Std.U32)
    (h : opt.regcheck.missing_location nv defs rpo_index loc = ok false) :
    ∀ v, v < nv.val → ∀ b (hd : v < defs.val.length), defBlock defs.val[v] = some b →
      ∀ hb : b < rpo_index.val.length, rpo_index.val[b] ≠ opt.cfg.NONE →
        ∃ hl : v < loc.val.length, loc.val[v] ≠ opt.regcheck.LOC_NONE := by
  unfold opt.regcheck.missing_location opt.regcheck.missing_location_loop at h
  have key := mloop _ (fun (s : Bool × Std.Usize) => s.2.val) (fun s => s.1) (fun (y : Bool) => y) nv.val
    (fun v => ∀ b (hd : v < defs.val.length), defBlock defs.val[v] = some b →
      ∀ hb : b < rpo_index.val.length, rpo_index.val[b] ≠ opt.cfg.NONE →
        ∃ hl : v < loc.val.length, loc.val[v] ≠ opt.regcheck.LOC_NONE)
    ?_ ?_ _ _ h rfl
  · intro v hv; exact key.2 v (by simp) hv
  · rintro ⟨m0, k0⟩ y hy
    simp only [opt.regcheck.missing_location_loop.body] at hy
    split at hy
    · simp [bind_tc_eq, bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy; simp at hge ⊢; omega
  · rintro ⟨m0, k0⟩ s' hs
    simp only [opt.regcheck.missing_location_loop.body] at hs
    split at hs
    · rename_i hlt
      rw [bind_eq_ok] at hs; obtain ⟨ds, hds, hs⟩ := hs
      obtain ⟨hdl, rfl⟩ := sidx_ok _ _ _ hds
      rw [bind_eq_ok] at hs; obtain ⟨blk, hblk, hs⟩ := hs
      rw [bind_eq_ok] at hs; obtain ⟨m1, hm1, hs⟩ := hs
      rw [bind_eq_ok] at hs; obtain ⟨k1, hk1, hs⟩ := hs
      simp at hs; subst hs
      have hk1v := add1_ok _ _ hk1
      refine ⟨by simp [hk1v], by simpa using hlt, fun hm => ?_⟩
      simp only at hm ⊢
      by_cases hmx : blk = core.num.Usize.MAX
      · have hm1' : m1 = m0 := by
          rw [InterfProofs.iteF (by rw [hmx]; simp)] at hm1; simp at hm1; exact hm1.symm
        subst hm1'
        refine ⟨hm, fun b _ hdb hb _ => ?_⟩
        rcases def_block_eq _ _ hblk with hs | ⟨hn, -⟩
        · rw [hs] at hdb; cases hdb
          have h1 : rpo_index.val.length ≤ Usize.max := by scalar_tac
          have hv : blk.val = Usize.max := by rw [hmx]; simp [core.num.Usize.MAX]
          omega
        · rw [hn] at hdb; cases hdb
      · have hsome : defBlock defs.val[k0.val] = some blk.val := by
          rcases def_block_eq _ _ hblk with hs | ⟨-, hm'⟩
          · exact hs
          · exact absurd hm' hmx
        rw [InterfProofs.iteT (bne_iff_ne.mpr hmx)] at hm1
        refine ⟨?_, fun b _ hdb hb hn => ?_⟩
        · split at hm1
          · rw [bind_eq_ok] at hm1; obtain ⟨i1, hi1, hm1⟩ := hm1
            split at hm1
            · rw [bind_eq_ok] at hm1; obtain ⟨i2, hi2, hm1⟩ := hm1
              split at hm1
              · simp at hm1; subst hm1; simp at hm
              · simp at hm1; subst hm1; exact hm
            · simp at hm1; subst hm1; exact hm
          · simp at hm1; subst hm1; exact hm
        · rw [hsome] at hdb; cases hdb
          have hlt2 : blk < Slice.len rpo_index := by simpa using hb
          rw [InterfProofs.iteT hlt2] at hm1
          rw [bind_eq_ok] at hm1; obtain ⟨i1, hi1, hm1⟩ := hm1
          obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hi1
          rw [InterfProofs.iteT (by simpa using hn)] at hm1
          rw [bind_eq_ok] at hm1; obtain ⟨i2, hi2, hm1⟩ := hm1
          obtain ⟨hl, rfl⟩ := sidx_ok _ _ _ hi2
          refine ⟨hl, fun e => ?_⟩
          rw [InterfProofs.iteT e] at hm1; simp at hm1; subst hm1; simp at hm
    · simp at hs

end BeamcCore.Opt.LivenessProofs
