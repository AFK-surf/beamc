import BeamcProofs.RouteB.Checker.CheckFollows
import BeamcProofs.RouteB.Checker.MacroPred
import BeamcProofs.RouteB.Checker.Raising

/-!
# The producer's flag at a builtin call is the code's own check (U1-CALL-SITE; P2)

The producer pushes a direct builtin call's barrier with the flag `own_check` answers. `MacroBounds.LocalCheck` is the
same test on the function's shared data (`P.W g`):

* `localCheck_of_own`, `not_localCheck_of_own`: the flag at an accepted call decides `LocalCheck`;
* `not_localCheck_of_checkAt`: a check the producer folds (`CheckAt`) is no `LocalCheck`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.OwnCheck

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace (Rest)
open BeamcProofs.RouteB.Checker.CheckFollows (eqTarget_inv)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds (LocalCheck)
open BeamcProofs.RouteB.Checker.MacroPred (prop_block_congr)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.CutCallProp (ownCheckAt_inv)

variable {World : Type}

/-- `own_check_at` finds the branch two ops after the call. -/
theorem jcc_of_ownCheckAt {mf : BeamcCore.Mach.mach.PhysMachFunction} {cret : U8} {q : Usize}
    (h : mach_verify.segprod.own_check_at (alloc.vec.Vec.deref mf.ops) cret q = ok true) :
    ∃ l, mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧ ∀ i : Usize, i.val = q.val + 2 → ∃ mo,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops i = ok mo ∧
        mach_verify.segprod.eq_target mo = ok l := by
  obtain ⟨op1, op2, l, -, h2, -, hl, ne⟩ := ownCheckAt_inv h
  rw [BeamcProofs.Ssa.deref_val] at h2
  have e := eqTarget_inv hl (by
    intro h'
    refine ne (h'.trans ?_)
    unfold opt_verify.seg.NONE ssa_sym.sym.NONE
    rfl)
  refine ⟨l, by rw [h2, e], fun i hi => ⟨op2, ?_, hl⟩⟩
  have h2' : mf.ops.val[i.val]? = some op2 := by rw [hi]; exact h2
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h2']

/-- **The producer's flag**, unfolded: the check's shape, and what `prop_block` answers at its target. -/
theorem ownCheck_inv {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize} {own : Bool}
    (h : mach_verify.segprod.own_check p mf q = ok own) :
    (mach_verify.segprod.own_check_at (alloc.vec.Vec.deref mf.ops) p.ri.cret q = ok false ∧ own = false) ∨
      (mach_verify.segprod.own_check_at (alloc.vec.Vec.deref mf.ops) p.ri.cret q = ok true ∧
        ∃ l, mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧ mach_verify.segprod.prop_block p mf l = ok (!own)) := by
  unfold mach_verify.segprod.own_check at h
  dsimp only at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    exact .inl ⟨hb, (Result.ok_injective h).symm⟩
  | true =>
    rw [if_pos rfl] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l, hj, at_⟩ := jcc_of_ownCheckAt hb
    have hv : i.val = q.val + 2 := by
      have e := UScalar.add_equiv q 2#usize
      rw [hi] at e
      simpa using e.2.1
    obtain ⟨mo', hmo', hl⟩ := at_ i hv
    obtain rfl := Result.ok_injective (hmo.symm.trans hmo')
    obtain rfl := Result.ok_injective (ht.symm.trans hl)
    refine .inr ⟨hb, t, hj, ?_⟩
    cases b1 with
    | true =>
      rw [if_pos rfl] at h
      rw [← Result.ok_injective h]
      exact hb1
    | false =>
      rw [if_neg Bool.false_ne_true] at h
      rw [← Result.ok_injective h]
      exact hb1

section
variable {P : WProg World} {g : Nat} {p : mach_verify.segprod.Prod} {q : Usize}

/-- **The flag is set: the code checks the call itself.** `r`: the call's producer has the function's shared data. -/
theorem localCheck_of_own (r : Rest (P.W g).p0 p) (h : mach_verify.segprod.own_check p (P.W g).mf q = ok true) :
    LocalCheck P g q.val := by
  rcases ownCheck_inv h with ⟨-, h⟩ | ⟨h1, l, h2, h3⟩
  · cases h
  · rw [r.ri] at h1
    rw [prop_block_congr r] at h3
    exact .inl ⟨q, l, rfl, h1, h2, fun e => by rw [h3] at e; cases Result.ok_injective e⟩

/-- **The flag is not set: it does not** (at a non-`CallInd` op). -/
theorem not_localCheck_of_own (r : Rest (P.W g).p0 p) (h : mach_verify.segprod.own_check p (P.W g).mf q = ok false)
    (hni : ∀ rn n, (P.W g).mf.ops.val[q.val]? ≠ some (.CallInd rn n)) :
    ¬ LocalCheck P g q.val := by
  rintro (⟨q', l', hq, h1, h2, h3⟩ | ⟨rn, n, -, -, -, hopi, -⟩)
  · obtain rfl : q' = q := UScalar.eq_of_val_eq hq
    rcases ownCheck_inv h with ⟨h, -⟩ | ⟨-, l, h4, h5⟩
    · rw [r.ri, h1] at h
      cases Result.ok_injective h
    · rw [h4] at h2
      cases h2
      rw [prop_block_congr r] at h5
      exact h3 h5
  · exact hni rn n hopi

/-- **A check the producer folds is not the code's own.** -/
theorem not_localCheck_of_checkAt {l : U32} (K : CheckAt (P.W g).p0 (P.W g).mf q l) : ¬ LocalCheck P g q.val := by
  intro hlc
  rcases hlc with ⟨_, _, _, _, h2, h3⟩ | ⟨_, _, _, _, _, _, hlbl, _⟩
  · rw [K.jcc] at h2
    cases h2
    exact h3 K.prop
  · obtain ⟨_, _, hcmp, _⟩ := K.cmp
    rw [hcmp] at hlbl
    cases hlbl

end

end BeamcProofs.RouteB.Checker.OwnCheck
