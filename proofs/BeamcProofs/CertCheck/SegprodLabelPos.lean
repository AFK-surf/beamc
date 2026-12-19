import BeamcProofs.CertCheck.SegprodAbsorbStep
import BeamcProofs.CertCheck.ApplyGc
import BeamcProofs.Opt.EscapeLoop

/-!
# The producer's label table (SEGPROD `LabelPosOK`, P4)

`produce` fills `label_pos` by one scan of the function's ops (`produce_loop0`, `segprod.rs`
`label_pos[l] = i` for each `Label l` at `i`), from a table of `NOPOS`. **`LP v lp`**: every entry
that is not `NOPOS` is the position of a `Label` with that id. The scan keeps it
(`produce_loop0_lp`), so the table the producer's calls read meets `LabelPosOK` at every label
(`labelPosOK_of_lp`), the premise of `absorb_jmp_step`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- Every entry of `lp` other than `NOPOS` is the position of a `Label` with the entry's id. -/
def LP (v : alloc.vec.Vec beamc_core.mach.MachOp) (lp : alloc.vec.Vec Usize) : Prop :=
  ∀ (l : Nat) (x : Usize), lp.val[l]? = some x → x ≠ mach_verify.segprod.NOPOS →
    ∃ l' : U32, v.val[x.val]? = some (.Label l') ∧ l'.val = l

/-- A table of `NOPOS` meets `LP`. -/
theorem LP.of_nopos {v : alloc.vec.Vec beamc_core.mach.MachOp} {lp : alloc.vec.Vec Usize}
    (h : ∀ x ∈ lp.val, x = mach_verify.segprod.NOPOS) : LP v lp := by
  intro l x hx hne
  exact absurd (h x (List.mem_of_getElem? hx)) hne

/-- **One scan step keeps `LP`.** -/
theorem produce_loop0_body_lp {v : alloc.vec.Vec beamc_core.mach.MachOp}
    {lp lp' : alloc.vec.Vec Usize} {i i' : Usize} (inv : LP v lp)
    (h : mach_verify.segprod.produce_loop0.body v lp i = ok (cont (lp', i'))) : LP v lp' := by
  unfold mach_verify.segprod.produce_loop0.body at h
  by_cases hi : i < alloc.vec.Vec.len v
  · rw [if_pos hi] at h
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
    obtain ⟨lp1, hlp1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    generalize hm : v.val[i.val] = mo at hlp1
    cases mo
    case Label l =>
      dsimp only at hlp1
      obtain ⟨j, hj, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
      have hjv : j.val = l.val := by
        simp only [lift] at hj
        rw [← Result.ok_injective hj]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      by_cases hjl : j < alloc.vec.Vec.len lp
      · rw [if_pos hjl] at hlp1
        obtain ⟨j2, hj2, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
        have hj2v : j2 = j := by
          simp only [lift] at hj hj2
          rw [← Result.ok_injective hj, ← Result.ok_injective hj2]
        subst hj2v
        obtain ⟨pr, hpr, hlp1⟩ := (bind_eq_ok _ _ _).mp hlp1
        obtain ⟨-, -, hset⟩ := BeamcProofs.CertCheck.ApplyGc.vec_index_mut_ok' hpr
        obtain ⟨a, back⟩ := pr
        dsimp only at hlp1 hset
        have e := Result.ok_injective hlp1
        subst e
        intro l2 x hx hne
        rw [hset i] at hx
        by_cases heq : j.val = l2
        · subst heq
          have hlen : j.val < lp.val.length := by scalar_tac
          rw [List.getElem?_set_self hlen] at hx
          obtain rfl := Option.some.inj hx
          exact ⟨l, by rw [List.getElem?_eq_getElem hlt, hm], hjv.symm⟩
        · rw [List.getElem?_set_ne heq] at hx
          exact inv l2 x hx hne
      · rw [if_neg hjl] at hlp1
        cases Result.ok_injective hlp1
        exact inv
    all_goals (dsimp only at hlp1; cases Result.ok_injective hlp1; exact inv)
  · rw [if_neg hi] at h
    cases Result.ok_injective h

/-- **The scan keeps `LP`** (`produce_loop0`). -/
theorem produce_loop0_lp {v : alloc.vec.Vec beamc_core.mach.MachOp}
    {lp lp' : alloc.vec.Vec Usize} {i : Usize} (inv : LP v lp)
    (h : mach_verify.segprod.produce_loop0 v lp i = ok lp') : LP v lp' := by
  unfold mach_verify.segprod.produce_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Usize × Usize) => mach_verify.segprod.produce_loop0.body v x.1 x.2)
    (fun x => LP v x.1) (fun y => LP v y) ?_ ?_ (lp, i) lp' inv h
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ha hs
    exact produce_loop0_body_lp ha hs
  · rintro ⟨a, b⟩ y ha hs
    unfold mach_verify.segprod.produce_loop0.body at hs
    dsimp only at hs
    split at hs
    · obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨_, _, hs⟩ := (bind_eq_ok _ _ _).mp hs
      cases Result.ok_injective hs
    · have e := Result.ok_injective hs
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact ha

/-- **`LP` gives `LabelPosOK`** for a product whose table meets `LP` on the function's ops. -/
theorem labelPosOK_of_lp {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : LP mf.ops p.label_pos) (l : U32) : LabelPosOK p mf l := by
  intro hne
  unfold labelAt at hne ⊢
  split at hne
  · rename_i x hx
    have hne' : x ≠ mach_verify.segprod.NOPOS := fun e => hne (congrArg _ e)
    obtain ⟨l', hl', hv⟩ := h l.val x hx hne'
    have : l' = l := UScalar.eq_of_val_eq hv
    subst this
    exact hl'
  · exact absurd rfl hne

end BeamcProofs.CertCheck.SegprodTrace
