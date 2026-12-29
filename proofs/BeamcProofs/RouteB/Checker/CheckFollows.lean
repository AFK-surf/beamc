import BeamcProofs.RouteB.Checker.PropAtBlock
import BeamcProofs.Top.CutCallProp

/-!
# The whole-program check of a call is the producer's (CALL-PROP-CHECK, P4)

`check_of_follows`: where `check_program_cut` accepts the check after a call (`check_follows`), the producer reads the
same ops as the call's check and folds it.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CheckFollows

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodSound (cond_eq_true)
open BeamcProofs.RouteB.Checker.PropAtBlock (propBlock_of_propAt)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Top.CutCallProp

section Check
variable {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}

private theorem index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h]

/-- What the whole-program check takes as a call's exception value, the producer does. -/
theorem excValue_call {q : Usize} {f n : U32} {v : U64} (hop : mf.ops.val[q.val]? = some (.CallFunc f n))
    (h : mach_verify.segprod.exc_value (.CallFunc f n) = ok (some v)) :
    mach_verify.segprod.call_exc_value p mf q v = ok true := by
  unfold mach_verify.segprod.exc_value at h
  dsimp only at h
  obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold mach_verify.segprod.call_exc_value
  rw [index_of hop]
  simp only [bind_ok, ht]
  split at h
  · rename_i e
    have e1 := Option.some.inj (Result.ok_injective h)
    rw [if_pos e, ← e1]
    simp
  · rename_i e
    have e1 := Option.some.inj (Result.ok_injective h)
    rw [if_neg e, ← e1]
    simp

theorem eqTarget_inv {op : beamc_core.mach.MachOp} {l : U32} (h : mach_verify.segprod.eq_target op = ok l)
    (hl : l ≠ opt_verify.seg.NONE) : op = .Jcc .Eq l := by
  unfold mach_verify.segprod.eq_target at h
  cases op
  case Jcc c m =>
    dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      rw [e] at hb
      rw [cond_eq_true hb, Result.ok_injective h]
    · exact absurd (Result.ok_injective h).symm hl
  all_goals exact absurd (Result.ok_injective h).symm hl

theorem isCmp_inv {op : beamc_core.mach.MachOp} {r : U8} {k : U64}
    (h : mach_verify.segprod.is_cmp_value op r k = ok true) :
    ∃ imm : I32, op = .CmpRI r imm ∧
      ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k := by
  unfold mach_verify.segprod.is_cmp_value at h
  cases op
  case CmpRI a imm =>
    dsimp only at h
    split at h
    · rename_i e
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
      have e1 : j = k := of_decide_eq_true (Result.ok_injective h)
      exact ⟨imm, by rw [e], i, hi, by rw [← e1]; exact hj⟩
    · cases Result.ok_injective h
  all_goals cases Result.ok_injective h

/-- `prop_at` refuses a label past the table. -/
theorem propAt_lt {ops : Slice beamc_core.mach.MachOp} {labels : Slice Usize} {nb : Usize} {cret : U8} {frame l : U32}
    (h : mach_verify.segprod.prop_at ops labels nb cret frame l = ok true) : l.val < labels.val.length := by
  unfold mach_verify.segprod.prop_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv : i.val = l.val := by
    simp only [lift] at hi
    rw [← Result.ok_injective hi]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  dsimp only at h
  split at h
  · cases Result.ok_injective h
  · rename_i hge
    have : ¬ labels.val.length ≤ i.val := by first | simpa [Slice.len] using hge | scalar_tac
    omega

/-- `excValue_call` at a `CallInd`, where it is the last one the producer went over. -/
theorem excValue_ind {q : Usize} {r : U8} {n : U32} {v : U64} (hop : mf.ops.val[q.val]? = some (.CallInd r n))
    (h : mach_verify.segprod.exc_value (.CallInd r n) = ok (some v)) (last : p.last_callind = q) :
    mach_verify.segprod.call_exc_value p mf q v = ok true := by
  unfold mach_verify.segprod.exc_value at h
  have e1 := Option.some.inj (Result.ok_injective h)
  unfold mach_verify.segprod.call_exc_value
  rw [index_of hop]
  simp [← e1, last]

/-- **An accepted `check_follows` after a call is the producer's check**: the
block passes `prop_block`, and the `CmpRI` and the `Jcc` are right after the call, for the value `v`. The producer's
register roles (`cret`), cuts (`cut`), label table (`pos`, `LabelTables.labelPos_of`) and frame (`fr`) are the check's.
-/
theorem check_of_follows {labels : Slice Usize} {nb : Usize} {frame : U32} {q : Usize} {v : U64}
    (h : mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) labels nb p.ri.cret frame v q = ok true)
    (small : labels.val.length ≤ opt_verify.seg.NONE.val)
    (cut : ∀ l : U32, nb.val ≤ l.val → mach_verify.segprod.cut_of p l = ok opt_verify.seg.NONE)
    (pos : ∀ (l : U32) (x : Usize), labels.val[l.val]? = some x → p.label_pos.val[l.val]? = some x)
    (fr : p.frame = if frame = 0#u32 then none else some frame) :
    ∃ l, mach_verify.segprod.prop_block p mf l = ok true ∧ mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧
      ∃ imm : I32, mf.ops.val[q.val + 1]? = some (.CmpRI p.ri.cret imm) ∧
        ∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok v := by
  obtain ⟨op1, op2, l, h1, h2, h3, h4, h5⟩ := checkFollows_inv h
  rw [deref_val] at h1 h2
  have hl : l ≠ opt_verify.seg.NONE := by
    rintro rfl
    have := propAt_lt h5
    omega
  obtain ⟨imm, rfl, hi⟩ := isCmp_inv h3
  rw [eqTarget_inv h4 hl] at h2
  exact ⟨l, propBlock_of_propAt h5 cut (fun l' x hx _ => pos l' x hx) fr, h2, imm, h1, hi⟩

/-- **What the producer takes a primitive's call by** (`exc_folds`): the check right after it, against `k`, to the
propagation block. -/
theorem excFolds_inv {pos : Usize} {k : U64} (h : mach_verify.segprod.exc_folds p mf pos k = ok true) :
    ∃ (l : U32) (imm : I32), mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret imm) ∧
      (∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧ mach_verify.segprod.prop_block p mf l = ok true := by
  unfold mach_verify.segprod.exc_folds at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi : i.val = pos.val + 2 := by
    have := UScalar.add_equiv pos 2#usize
    rw [hi] at this
    simp at this
    omega
  dsimp only at h
  split at h
  swap
  · cases Result.ok_injective h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi2 : i2.val = pos.val + 1 := by
    have := UScalar.add_equiv pos 1#usize
    rw [hi2] at this
    simp at this
    omega
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, e⟩ := vidx_ok _ _ _ hmo
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · cases Result.ok_injective h
  rename_i hbt
  rw [hbt] at hb
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl1, e1⟩ := vidx_ok _ _ _ hmo1
  obtain ⟨t, ht, h'⟩ := (bind_eq_ok _ _ _).mp h
  split at h'
  swap
  · cases Result.ok_injective h'
  rename_i hne
  obtain ⟨imm, rfl, him⟩ := isCmp_inv hb
  obtain rfl := eqTarget_inv ht (by simpa using hne)
  exact ⟨t, imm, by rw [← vi2, List.getElem?_eq_getElem hl, e], him, by rw [← vi, List.getElem?_eq_getElem hl1, e1], h'⟩

end Check

end BeamcProofs.RouteB.Checker.CheckFollows
