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

/-- An `imms` entry the literals say matches. -/
def ImmMatch (ρ : Nat → BitVec 64) (T : Arena) (E : WEnv) (lits : certcheck_word.Lits)
    (imms : Slice (U64 × U64)) (w : U32) : Prop :=
  ∃ q ∈ imms.val, ρ w.val &&& q.1.bv = q.2.bv ∧ (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T w)

/-- Entry `k` of `imms` the literals say does not match. -/
def ImmMiss (ρ : Nat → BitVec 64) (T : Arena) (E : WEnv) (lits : certcheck_word.Lits)
    (imms : Slice (U64 × U64)) (w : U32) (k : Nat) (hk : k < imms.val.length) : Prop :=
  ρ w.val &&& imms.val[k].1.bv ≠ imms.val[k].2.bv ∧ (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T w)

set_option maxHeartbeats 2000000 in
/-- **`type_set_rule`'s loop over the immediate patterns.** -/
theorem ts_loop1 (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {v : alloc.vec.Vec (U32 × Bool)}
    (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ ⟨v⟩) {w : U32} {imms : Slice (U64 × U64)}
    {ar ar' : Arena} {it' iaf' : Bool}
    (h : certcheck_mach.path_check.type_set_rule_loop1 ar v w imms false true 0#usize
      = ok (ar', it', iaf')) :
    Grows ar ar' ∧ (Grows ar' T → (it' = true → ImmMatch ρ T E ⟨v⟩ imms w) ∧
      (iaf' = true → ∀ k (hk : k < imms.val.length), ImmMiss ρ T E ⟨v⟩ imms w k hk)) := by
  unfold certcheck_mach.path_check.type_set_rule_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × Bool × Bool × Usize) => Grows ar st.1 ∧ (Grows st.1 T →
      (st.2.1 = true → ImmMatch ρ T E ⟨v⟩ imms w) ∧
      (st.2.2.1 = true → ∀ k (hk : k < imms.val.length), k < st.2.2.2.val →
        ImmMiss ρ T E ⟨v⟩ imms w k hk)))
    (fun (r : Arena × Bool × Bool) => Grows ar r.1 ∧ (Grows r.1 T →
      (r.2.1 = true → ImmMatch ρ T E ⟨v⟩ imms w) ∧
      (r.2.2 = true → ∀ k (hk : k < imms.val.length), ImmMiss ρ T E ⟨v⟩ imms w k hk)))
    ?_ ?_ _ _ ⟨Grows.refl _, fun _ => ⟨fun e => by cases e, fun _ k _ hk => by
      simp at hk⟩⟩ h
  · rintro ⟨a1, it, iaf, j⟩ ⟨a2, it2, iaf2, j2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop1.body at step
    dsimp only at step
    split at step
    · rename_i hj
      obtain ⟨⟨mask, imm⟩, hpj, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨b1, lhs⟩, hlhs, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨iv, b2⟩, hiv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨it1, hit1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bn, hbn, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨iaf1, hiaf1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, hj1, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := step
      obtain ⟨hjl, hpe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hpj
      have hj1v := BeamcProofs.Ssa.add1_ok _ _ hj1
      obtain ⟨g1, hm⟩ := masked_spec hp small hovT hlhs
      obtain ⟨g2, hivv⟩ := imm_val hp hovT hiv
      refine ⟨g0.trans (g1.trans g2), fun hg => ?_⟩
      have g1T : Grows b1 T := g2.trans hg
      obtain ⟨hmv, hml⟩ := hm g1T
      have hiv' := hivv hg
      rw [ofNat_val_u64] at hiv'
      obtain ⟨i1, i2⟩ := inv ((g1.trans g2).trans hg)
      refine ⟨fun e => ?_, fun e k hk hkj => ?_⟩
      · split at hit1
        · rename_i hbt
          obtain ⟨heq, hlv⟩ := says_eq_sound hp hg hl (hb.trans (by rw [hbt]))
          refine ⟨(mask, imm), hpe ▸ List.getElem_mem hjl, ?_, fun hL => hml (hlv hL).1⟩
          rw [← hmv, heq, hiv']
        · ok_inj hit1; subst hit1; exact i1 e
      · split at hiaf1
        · rename_i hbt
          ok_inj hiaf1; subst hiaf1
          by_cases hkj' : k < j.val
          · exact i2 e k hk hkj'
          · have hkeq : k = j.val := by omega
            subst hkeq
            obtain ⟨hne, hlv⟩ := says_ne_sound hp hg hl (hbn.trans (by rw [hbt]))
            refine ⟨?_, fun hL => hml (hlv hL).1⟩
            have hq : imms.val[j.val] = (mask, imm) := hpe.symm
            rw [hq]
            intro e2; apply hne; rw [hmv, e2, hiv']
        · ok_inj hiaf1; subst hiaf1; cases e
    · simp at step
  · rintro ⟨a1, it, iaf, j⟩ y ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop1.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i hj
      ok_inj step; subst step
      refine ⟨g0, fun hg => ⟨(inv hg).1, fun e k hk => (inv hg).2 e k hk ?_⟩⟩
      simp only [Slice.len, not_lt] at hj
      have := hj; simp at this; omega

end TypeSet

end BeamcProofs.RouteB.Cut.Wexpand
