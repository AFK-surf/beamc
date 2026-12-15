import BeamcProofs.RouteB.Checker.WordSays

/-! # `type_set_rule` (rule 9, `W_TYPE_SET`, B3)

The rule plumbing of `W_TYPE_SET`: the literal set says the word's tag / mask patterns and the
boxed header subtag; F-A's `typeShape_sound` turns that into the type test's value.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section TypeSet

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- `LiveSub` passes from `Arena::alu And a b` to `a`. -/
theorem alu_and_live (hovT : T.overflow = false) {ar ar' : Arena} {a b r : U32}
    (h : ssa_sym.sym.Arena.alu ar .And a b = ok (r, ar')) (hg : Grows ar' T)
    (hl : BeamcProofs.RouteB.Cut.Word.LiveSub E T r) : BeamcProofs.RouteB.Cut.Word.LiveSub E T a := by
  have g1 : Grows ar ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, hca, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have tail : ∀ x y : U32, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (.And x y) : Result (U32 × Arena))
        = ok (r, ar') → BeamcProofs.RouteB.Cut.Word.LiveSub E T a := by
    intro x y hxy h
    split at h
    · rename_i exy
      ok_inj h
      obtain ⟨rfl, rfl⟩ := h
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · rw [← exy]; exact hl
    · obtain ⟨-, gr, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
      have hr : ar'.nodes.val[r.val]? = some (.And x y) := by
        rcases gr with g | g
        · rw [not_overflow_of_grows hg hovT] at g; cases g
        · exact g
      have hrT : (wArena T)[r.val]? = some (.And x y) := by rw [wArena_get, node_in_T hr hg]; rfl
      exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := a) hl hrT rfl
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [BeamcProofs.CertCheck.EvalStable.kidsW])
  cases ca with
  | some c =>
    have hx := imm_of_some hca
    have haT : (wArena T)[a.val]? = some (.Imm c) := by
      rw [wArena_get, node_in_T hx (g1.trans hg)]; rfl
    exact BeamcProofs.RouteB.Cut.Word.LiveSub.leaf haT rfl rfl
  | none =>
    dsimp only at h
    obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
    have hxy' : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      split at hxy
      · ok_inj hxy; exact .inl ⟨hxy.1.symm, hxy.2.symm⟩
      · ok_inj hxy; exact .inr ⟨hxy.1.symm, hxy.2.symm⟩
    exact tail x y hxy' h

/-- The masked word `type_set_rule` compares: `w` itself under `u64::MAX`, else `w & mask`. -/
theorem masked_spec (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {ar ar1 : Arena} {w lhs : U32} {mask : U64}
    (h : (if mask = core.num.U64.MAX then ok (ar, w) else do
        let (k, ar2) ← ssa_sym.sym.Arena.imm ar mask
        let (lhs1, ar3) ← ssa_sym.sym.Arena.alu ar2 beamc_core.mach.AluOp.And w k
        ok (ar3, lhs1) : Result (Arena × U32)) = ok (ar1, lhs)) :
    Grows ar ar1 ∧ (Grows ar1 T → ρ lhs.val = ρ w.val &&& mask.bv ∧
      (BeamcProofs.RouteB.Cut.Word.LiveSub E T lhs → BeamcProofs.RouteB.Cut.Word.LiveSub E T w)) := by
  split at h
  · rename_i hm
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Grows.refl _, fun _ => ⟨?_, id⟩⟩
    subst hm
    have : (core.num.U64.MAX : U64).bv = BitVec.allOnes 64 := by
      unfold core.num.U64.MAX; rfl
    rw [this, BitVec.and_allOnes]
  · obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨lhs1, ar3⟩, hal, h⟩ := (bind_eq_ok _ _ _).mp h
    change ok (ar3, lhs1) = ok (ar1, lhs) at h
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨g1, hkv⟩ := imm_val hp hovT hk
    obtain ⟨g2', hav⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hal
    have g2 : Grows ar2 ar1 := g2'
    refine ⟨g1.trans g2, fun hg => ⟨?_, alu_and_live hovT hal hg⟩⟩
    rw [hav T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) hg.1
      (not_overflow_of_grows hg hovT), hkv (g2.trans hg), ofNat_val_u64]
    rfl

end TypeSet

end BeamcProofs.RouteB.Cut.Wexpand
