import BeamcProofs.RouteB.Checker.WordSays
import BeamcProofs.RouteB.Checker.VlkLive
import BeamcProofs.Sim.ReprRules.TypeShape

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
    change ok (ar3, lhs1) = _ at h
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨g1, hkv⟩ := imm_val hp hovT hk
    obtain ⟨g2', hav⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hal
    have g2 : Grows _ _ := g2'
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
    (h : certcheck_mach.path_check.type_set_rule_loop0 ar ⟨v⟩ w imms false true 0#usize
      = ok (ar', it', iaf')) :
    Grows ar ar' ∧ (Grows ar' T → (it' = true → ImmMatch ρ T E ⟨v⟩ imms w) ∧
      (iaf' = true → ∀ k (hk : k < imms.val.length), ImmMiss ρ T E ⟨v⟩ imms w k hk)) := by
  unfold certcheck_mach.path_check.type_set_rule_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × Bool × Bool × Usize) => Grows ar st.1 ∧ (Grows st.1 T →
      (st.2.1 = true → ImmMatch ρ T E ⟨v⟩ imms w) ∧
      (st.2.2.1 = true → ∀ k (hk : k < imms.val.length), k < st.2.2.2.val →
        ImmMiss ρ T E ⟨v⟩ imms w k hk)))
    (fun (r : Arena × Bool × Bool) => Grows ar r.1 ∧ (Grows r.1 T →
      (r.2.1 = true → ImmMatch ρ T E ⟨v⟩ imms w) ∧
      (r.2.2 = true → ∀ k (hk : k < imms.val.length), ImmMiss ρ T E ⟨v⟩ imms w k hk)))
    ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, it, iaf, j⟩ ⟨a2, it2, iaf2, j2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop0.body at step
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
          · have hkeq : k = j.val := by dsimp only at hkj; omega
            subst hkeq
            obtain ⟨hne, hlv⟩ := says_ne_sound hp hg hl (hbn.trans (by rw [hbt]))
            refine ⟨?_, fun hL => hml (hlv hL).1⟩
            have hq : imms.val[j.val] = (mask, imm) := hpe.symm
            rw [hq]
            intro e2; apply hne; rw [hmv, e2, hiv']
        · ok_inj hiaf1; subst hiaf1; cases e
    · simp at step
  · rintro ⟨a1, it, iaf, j⟩ y ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop0.body at step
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
      show k < j.val
      simp only [Slice.len, not_lt] at hj
      have := hj; simp at this; omega
  · refine ⟨Grows.refl _, fun _ => ⟨fun e => ?_, fun _ k _ hk => ?_⟩⟩
    · cases e
    · simp at hk

theorem eq_some_true_u64 {a b : Option U64} {r : Bool}
    (h : BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.PartialEqU64 a b = ok r)
    (hr : r = true) : a = b := by
  subst hr
  cases a <;> cases b <;>
    simp_all [BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU64.eq,
      core.cmp.PartialEqU64, read_discriminant, liftFun2] <;>
    first | decide | (revert h; decide) | skip

theorem opt_ne_false_u64 {o : Option U64} {x : U64}
    (h : core.cmp.PartialEq.ne.trait_default
      (BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) o (some x) = ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbt : b = true := by cases b <;> simp_all
  subst hbt
  simp only [BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption,
    BeamcCore.CertCheck.core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
  exact eq_some_true_u64 hb rfl

/-- A header-subtag node of `w`: `Load(w - 2) & 60`. -/
def HdrNode (ρ : Nat → BitVec 64) (T : Arena) (w p : U32) : Prop :=
  ∃ x a1 e : U32, (wArena T)[x.val]? = some (.Load a1 e) ∧ ρ a1.val = ρ w.val - 2#64 ∧
    ρ p.val = ρ x.val &&& 60#64

theorem subtag_mask_bv : (abi.HDR_SUBTAG_MASK : U64).bv = 60#64 := by
  unfold abi.HDR_SUBTAG_MASK; rfl

set_option maxHeartbeats 2000000 in
/-- **`header_subtag_of`**: a found node is `w`'s header word masked by `HDR_SUBTAG_MASK`. -/
theorem header_subtag_of_sound (hp : PathVal (wArena T) E ρ) {ar ar1 : Arena} (hg : Grows ar T)
    {lit w p ep : U32}
    (h : certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar1)) :
    ar1 = ar ∧ ∃ x a1 : U32, (wArena T)[x.val]? = some (.Load a1 ep) ∧ ρ a1.val = ρ w.val - 2#64 ∧
      ρ p.val = ρ x.val &&& 60#64 := by
  unfold certcheck_mach.path_check.header_subtag_of at h
  obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n <;> try (dsimp only at h; ok_inj h; exact h.1.elim)
  case SetCC c p0 q0 =>
    try dsimp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg1 := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
    cases n1 <;> try (dsimp only at h; ok_inj h; exact h.1.elim)
    case And a b =>
      try dsimp only at h
      obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x, m⟩, hxm, h⟩ := (bind_eq_ok _ _ _).mp h
      have hxm' : (x = a ∧ m = b) ∨ (x = b ∧ m = a) := by
        split at hxm
        · ok_inj hxm; exact .inl ⟨hxm.1.symm, hxm.2.symm⟩
        · ok_inj hxm; exact .inr ⟨hxm.1.symm, hxm.2.symm⟩
      obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hb2v : b2 = true
      · simp only [hb2v, ↓reduceIte, if_true, if_false] at h; ok_inj h; exact h.1.elim
      simp only [hb2v, ↓reduceIte, if_true, if_false] at h
      have hb2f : b2 = false := by simpa using hb2v
      rw [hb2f] at hb2
      have hm60 := opt_ne_false_u64 hb2
      rw [hm60] at ho1
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hg2 := BeamcProofs.CertCheck.ArenaOk.get_ok hn2
      cases n2 <;> try (dsimp only at h; ok_inj h; exact h.1.elim)
      case Load a1 e =>
        try dsimp only at h
        by_cases hep : e = ep
        swap
        · rw [if_neg hep] at h; ok_inj h; exact h.1.elim
        rw [if_pos hep] at h
        subst e
        obtain ⟨p1, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · rename_i hb3t
          ok_inj h
          obtain ⟨hpp, rfl⟩ := h
          simp only [Option.some.injEq] at hpp
          subst hpp
          subst hb3t
          have hpq := BeamcProofs.CertCheck.MemReadSem.pair_eq_true hb3
          subst hpq
          refine ⟨rfl, x, a1, word_node hg2 hg rfl, base_off_m2 hp hg hp1, ?_⟩
          have hand := hp.band _ _ _ (word_node hg1 hg rfl)
          simp only [u] at hand
          have hmT : (wArena T)[m.val]? = some (.Imm abi.HDR_SUBTAG_MASK) := by
            rw [wArena_get, node_in_T (imm_of_some ho1) hg]; rfl
          have hmv : ρ m.val = 60#64 := by rw [hp.imm _ _ hmT, ofNat_val_u64, subtag_mask_bv]
          rw [hand]
          rcases hxm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hmv]
          · rw [hmv, BitVec.and_comm]
        · ok_inj h; exact h.1.elim

/-- `header_subtag_of`'s node as a `HdrNode`. -/
theorem header_subtag_of_node (hp : PathVal (wArena T) E ρ) {ar ar1 : Arena} (hg : Grows ar T)
    {lit w p ep : U32}
    (h : certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar1)) :
    ar1 = ar ∧ HdrNode ρ T w p := by
  obtain ⟨e1, x, a1, hx, ha1, hh⟩ := header_subtag_of_sound hp hg h
  exact ⟨e1, x, a1, ep, hx, ha1, hh⟩

set_option maxHeartbeats 2000000 in
/-- `header_subtag_of` does not change the arena. -/
theorem header_subtag_of_frame {ar ar1 : Arena} {lit w ep : U32} {o : Option U32}
    (h : certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (o, ar1)) : ar1 = ar := by
  unfold certcheck_mach.path_check.header_subtag_of at h
  obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n <;> try (dsimp only at h; ok_inj h; exact h.2.symm)
  case SetCC c p0 q0 =>
    dsimp only at h
    obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases n1 <;> try (dsimp only at h; ok_inj h; exact h.2.symm)
    case And a b =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x, m⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · ok_inj h; exact h.2.symm
      obtain ⟨n2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases n2 <;> try (dsimp only at h; ok_inj h; exact h.2.symm)
      case Load a1 e =>
        dsimp only at h
        split at h
        swap
        · ok_inj h; exact h.2.symm
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h <;> (ok_inj h; exact h.2.symm)

set_option maxHeartbeats 2000000 in
/-- **`header_operands`** (`type_set_rule`'s header loop): the arena is unchanged, and every
collected node is a header-subtag node of `w`. -/
theorem ts_hdrs (hp : PathVal (wArena T) E ρ) {ar ar' : Arena}
    {l : certcheck_word.Lits} {w ep : U32} {hdrs : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.header_operands ar l w ep = ok (hdrs, ar')) :
    ar' = ar ∧ (Grows ar T → ∀ p ∈ hdrs.val, HdrNode ρ T w p ∧ ∃ lit, certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar)) := by
  unfold certcheck_mach.path_check.header_operands certcheck_mach.path_check.header_operands_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × alloc.vec.Vec U32 × Usize) => st.1 = ar ∧ (Grows ar T → ∀ p ∈ st.2.1.val, HdrNode ρ T w p ∧ ∃ lit, certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar)))
    (fun (r : alloc.vec.Vec U32 × Arena) =>
      r.2 = ar ∧ (Grows ar T → ∀ p ∈ r.1.val, HdrNode ρ T w p ∧ ∃ lit, certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar)))
    ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, hd, i⟩ ⟨a2, hd2, i2⟩ ⟨rfl, inv⟩ step
    unfold certcheck_mach.path_check.header_operands_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨o, ar1⟩, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      have e1 := header_subtag_of_frame ho
      obtain ⟨⟨ar2, hdrs1⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, rfl, -⟩ := step
      cases o with
      | none =>
        ok_inj hm; obtain ⟨rfl, rfl⟩ := hm
        exact ⟨e1, inv⟩
      | some p =>
        try dsimp only at hm
        obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨v2, hv2, hm⟩ := (bind_eq_ok _ _ _).mp hm
        ok_inj hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨e1, fun hg q hq => ?_⟩
        have hnode := (header_subtag_of_node hp hg ho).2
        split at hv2
        · ok_inj hv2; subst hv2; exact inv hg q hq
        · rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv2] at hq
          rcases List.mem_append.mp hq with hq | hq
          · exact inv hg q hq
          · simp at hq; subst hq; exact ⟨hnode, _, by rw [e1] at ho; exact ho⟩
    · simp at step
  · rintro ⟨a1, hd, i⟩ y ⟨rfl, inv⟩ step
    unfold certcheck_mach.path_check.header_operands_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact ⟨rfl, inv⟩
  · exact ⟨rfl, fun _ p hp => by simp [alloc.vec.Vec.new] at hp⟩

/-- Some collected header node equals some subtag. -/
def SubMatch (ρ : Nat → BitVec 64) (hdrs : alloc.vec.Vec U32) (subs : Slice U64) : Prop :=
  ∃ p ∈ hdrs.val, ∃ s ∈ subs.val, ρ p.val = s.bv

/-- Some collected header node differs from every subtag. -/
def SubMiss (ρ : Nat → BitVec 64) (hdrs : alloc.vec.Vec U32) (subs : Slice U64) : Prop :=
  ∃ p ∈ hdrs.val, ∀ s ∈ subs.val, ρ p.val ≠ s.bv

set_option maxHeartbeats 2000000 in
theorem ts_loop2_inner (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {v : alloc.vec.Vec (U32 × Bool)} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ ⟨v⟩)
    {subs : Slice U64} {hdrs : alloc.vec.Vec U32} {h : Usize} {ar ar' : Arena}
    {st st' an' : Bool}
    (hh : certcheck_mach.path_check.type_set_rule_loop1_loop0 ar ⟨v⟩ subs hdrs st h true 0#usize
      = ok (ar', st', an')) :
    Grows ar ar' ∧ (Grows ar' T → (st' = true → st = true ∨ SubMatch ρ hdrs subs) ∧
      (an' = true → ∀ (hh : h.val < hdrs.val.length), ∀ s ∈ subs.val, ρ (hdrs.val[h.val]).val ≠ s.bv)) := by
  unfold certcheck_mach.path_check.type_set_rule_loop1_loop0 at hh
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Bool × Bool × Usize) => Grows ar x.1 ∧ (Grows x.1 T →
      (x.2.1 = true → st = true ∨ SubMatch ρ hdrs subs) ∧
      (x.2.2.1 = true → ∀ (hh : h.val < hdrs.val.length) k (hk : k < subs.val.length),
        k < x.2.2.2.val → ρ (hdrs.val[h.val]).val ≠ (subs.val[k]).bv)))
    (fun (r : Arena × Bool × Bool) => Grows ar r.1 ∧ (Grows r.1 T →
      (r.2.1 = true → st = true ∨ SubMatch ρ hdrs subs) ∧
      (r.2.2 = true → ∀ (hh : h.val < hdrs.val.length), ∀ s ∈ subs.val,
        ρ (hdrs.val[h.val]).val ≠ s.bv)))
    ?_ ?_ _ _ ?_ hh
  · rintro ⟨a1, s1, n1, t⟩ ⟨a2, s2, n2, t2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop1_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨sv0, hsv0, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨sv, b1⟩, hsv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨s3, hs3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bn, hbn, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨n3, hn3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨t1, ht1, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := step
      obtain ⟨htl, hse⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsv0
      obtain ⟨hhl, hie⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
      have ht1v := BeamcProofs.Ssa.add1_ok _ _ ht1
      obtain ⟨g1, hsvv⟩ := imm_val hp hovT hsv
      refine ⟨g0.trans g1, fun hg => ?_⟩
      have hsvv' := hsvv hg
      rw [ofNat_val_u64] at hsvv'
      obtain ⟨i1, i2'⟩ := inv (g1.trans hg)
      refine ⟨fun e => ?_, fun e hh k hk hkt => ?_⟩
      · split at hs3
        · rename_i hbt
          obtain ⟨heq, -⟩ := says_eq_sound hp hg hl (hb.trans (by rw [hbt]))
          right
          exact ⟨i2, hie ▸ List.getElem_mem hhl, sv0, hse ▸ List.getElem_mem htl, by rw [heq, hsvv']⟩
        · ok_inj hs3; subst hs3; exact i1 e
      · split at hn3
        · rename_i hbt
          ok_inj hn3; subst hn3
          dsimp only at hkt
          by_cases hkt' : k < t.val
          · exact i2' e hh k hk hkt'
          · have hkeq : k = t.val := by omega
            subst hkeq
            obtain ⟨hne, -⟩ := says_ne_sound hp hg hl (hbn.trans (by rw [hbt]))
            rw [← hie, ← hse, ← hsvv']
            exact hne
        · ok_inj hn3; subst hn3; cases e
    · simp at step
  · rintro ⟨a1, s1, n1, t⟩ y ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop1_loop0.body at step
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
    · rename_i ht
      ok_inj step; subst step
      refine ⟨g0, fun hg => ⟨(inv hg).1, fun e hh s hs => ?_⟩⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      refine (inv hg).2 e hh k hk ?_
      show k < t.val
      simp only [Slice.len, not_lt] at ht
      have := ht; simp at this; omega
  · refine ⟨Grows.refl _, fun _ => ⟨fun e => .inl e, fun _ _ k _ hk => ?_⟩⟩
    simp at hk

set_option maxHeartbeats 2000000 in
theorem ts_loop2 (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {v : alloc.vec.Vec (U32 × Bool)} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ ⟨v⟩)
    {subs : Slice U64} {hdrs : alloc.vec.Vec U32} {ar ar' : Arena} {st' saf' : Bool}
    (hh : certcheck_mach.path_check.type_set_rule_loop1 ar ⟨v⟩ subs hdrs false false 0#usize
      = ok (ar', st', saf')) :
    Grows ar ar' ∧ (Grows ar' T → (st' = true → SubMatch ρ hdrs subs) ∧
      (saf' = true → SubMiss ρ hdrs subs)) := by
  unfold certcheck_mach.path_check.type_set_rule_loop1 at hh
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Bool × Bool × Usize) => Grows ar x.1 ∧ (Grows x.1 T →
      (x.2.1 = true → SubMatch ρ hdrs subs) ∧ (x.2.2.1 = true → SubMiss ρ hdrs subs)))
    (fun (r : Arena × Bool × Bool) => Grows ar r.1 ∧ (Grows r.1 T →
      (r.2.1 = true → SubMatch ρ hdrs subs) ∧ (r.2.2 = true → SubMiss ρ hdrs subs)))
    ?_ ?_ _ _ ?_ hh
  · rintro ⟨a1, s1, f1, j⟩ ⟨a2, s2, f2, j2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop1.body at step
    dsimp only at step
    split at step
    · rename_i hj
      obtain ⟨⟨a3, s3, an⟩, hin, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨f3, hf3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, rfl, rfl, -⟩ := step
      obtain ⟨g1, hi⟩ := ts_loop2_inner hp hovT hl hin
      refine ⟨g0.trans g1, fun hg => ?_⟩
      obtain ⟨i1, i2⟩ := inv (g1.trans hg)
      obtain ⟨hs, han⟩ := hi hg
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rcases hs e with e' | m
        · exact i1 e'
        · exact m
      · split at hf3
        · rename_i hant
          have hjl : j.val < hdrs.val.length := by simpa [alloc.vec.Vec.len] using hj
          exact ⟨hdrs.val[j.val], List.getElem_mem hjl, han hant hjl⟩
        · ok_inj hf3; subst hf3; exact i2 e
    · simp at step
  · rintro ⟨a1, s1, f1, j⟩ y ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop1.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact ⟨g0, inv⟩
  · refine ⟨Grows.refl _, fun _ => ⟨?_, ?_⟩⟩ <;> intro e <;> simp at e

set_option maxHeartbeats 800000 in
theorem word_rule_loop0_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop0 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop1_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop1 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop1.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop1.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop2_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop2 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop2.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop2.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop3_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop3 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop3.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop3.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop4_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop4 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop4 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop4.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop4.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop5_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop5 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop5 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop5.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop5.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop6_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop6 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop6 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop6.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop6.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

set_option maxHeartbeats 800000 in
theorem word_rule_loop7_sub {pre all r : certcheck_word.Lits} {i : Usize}
    (h : certcheck_mach.path_check.word_rule_loop7 pre all i = ok r)
    (hall : ∀ p ∈ all.v.val, p ∈ pre.v.val) : ∀ p ∈ r.v.val, p ∈ pre.v.val := by
  unfold certcheck_mach.path_check.word_rule_loop7 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_word.Lits × Usize) => ∀ p ∈ st.1.v.val, p ∈ pre.v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, p ∈ pre.v.val) ?_ ?_ _ _ hall h
  · rintro ⟨al, i⟩ ⟨al2, i2⟩ inv step
    unfold certcheck_mach.path_check.word_rule_loop7.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨al1, hal1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      unfold certcheck_word.Lits.push at hal1
      obtain ⟨v, hv, hal1⟩ := (bind_eq_ok _ _ _).mp hal1
      ok_inj hal1
      subst hal1
      intro p hp
      rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact inv p hp
      · simp at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        exact he ▸ List.getElem_mem hlt
    · simp at step
  · rintro ⟨al, i⟩ y inv step
    unfold certcheck_mach.path_check.word_rule_loop7.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact inv

theorem type_shape_nonempty {code : U16} {imms : Slice (U64 × U64)} {subs : Slice U64}
    (hs : certcheck_word.type_shape code = ok (some (imms, subs))) :
    imms.val ≠ [] ∨ subs.val ≠ [] := by
  have row := BeamcProofs.Sim.ReprRules.TypeShape.type_shape_table hs
  by_contra hc
  simp only [not_or, ne_eq, Decidable.not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [h1, h2] at row
  simp [BeamcProofs.Sim.ReprRules.TypeShape.tsTable] at row

/-- A header subtag node agreeing (or disagreeing with every subtag) per the literals. -/
def HdrSays (ρ : Nat → BitVec 64) (T ar : Arena) (w ep : U32) (subs : Slice U64) (yes : Bool) : Prop :=
  ∃ hdr, HdrNode ρ T w hdr ∧
    (∃ lit, certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some hdr, ar)) ∧
    (if yes then ∃ s ∈ subs.val, ρ hdr.val = s.bv else ∀ s ∈ subs.val, ρ hdr.val ≠ s.bv)

set_option maxHeartbeats 3000000 in
/-- **`type_set_rule`, the word level**: what an accepted rule says about `w`'s word (the tag /
mask patterns and the header subtag), and that `w`'s subgraph is live when the literals' are. -/
theorem type_set_words (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {ar ar' : Arena} {l : certcheck_word.Lits} {code : U16}
    {w ep : U32} {holds : Bool} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l)
    (hbin : code ≠ 8#u16 ∧ code ≠ 9#u16)
    (h : certcheck_mach.path_check.type_set_rule ar l code w holds ep = ok (true, ar'))
    (hg : Grows ar' T) :
    ∃ imms subs, certcheck_word.type_shape code = ok (some (imms, subs)) ∧
      Grows ar ar' ∧
      (BeamcProofs.RouteB.Cut.Word.LitsLive E T l → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) ∧
      (holds = true → (∃ p ∈ imms.val, ρ w.val &&& p.1.bv = p.2.bv) ∨
        (ρ w.val &&& 3#64 = 2#64 ∧ HdrSays ρ T ar w ep subs true)) ∧
      (holds = false → (∀ p ∈ imms.val, ρ w.val &&& p.1.bv ≠ p.2.bv) ∧
        (subs.val = [] ∨ ρ w.val &&& 3#64 ≠ 2#64 ∨ HdrSays ρ T ar w ep subs false)) := by
  obtain ⟨v⟩ := l
  unfold certcheck_mach.path_check.type_set_rule at h
  rw [if_neg hbin.1, if_neg hbin.2] at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => ok_inj h; exact h.1.elim
  | some pr =>
    obtain ⟨imms, subs⟩ := pr
    obtain ⟨⟨hdrs, ar1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨k3, ar2⟩, hk3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨tag, ar3⟩, htag, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨boxed, ar4⟩, hbx, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar5, it, iaf⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar6, st, saf⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ib, hib, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨nb, hnb, h⟩ := (bind_eq_ok _ _ _).mp h
    -- the decision: the arena ends at `ar6`, and what it read
    have dec : ar6 = ar' ∧ (holds = true → it = true ∨ (ib = true ∧ st = true)) ∧
        (holds = false → iaf = true ∧ (subs.val = [] ∨ nb = true ∨ (ib = true ∧ saf = true))) := by
      cases holds
      · simp only [Bool.false_eq_true, ↓reduceIte, if_true, if_false] at h
        by_cases hiaf : iaf = true
        · simp only [hiaf, ↓reduceIte, if_true, if_false] at h
          obtain ⟨be, hbe, h⟩ := (bind_eq_ok _ _ _).mp h
          have hbe' : be = true → subs.val = [] := by
            intro e; subst e
            simp only [core.slice.Slice.is_empty, Slice.len] at hbe
            ok_inj hbe
            simpa using hbe
          by_cases hbt : be = true
          · simp only [hbt, ↓reduceIte, if_true, if_false] at h; (try simp at h); (try ok_inj h)
            exact ⟨(by first | exact h | exact h.2 | exact h.2.1), fun e => (by cases e), fun _ => ⟨hiaf, .inl (hbe' hbt)⟩⟩
          · simp only [hbt, ↓reduceIte, if_true, if_false] at h
            by_cases hnbt : nb = true
            · simp only [hnbt, ↓reduceIte, if_true, if_false] at h; (try simp at h); (try ok_inj h)
              exact ⟨(by first | exact h | exact h.2 | exact h.2.1), fun e => (by cases e), fun _ => ⟨hiaf, .inr (.inl hnbt)⟩⟩
            · simp only [hnbt, ↓reduceIte, if_true, if_false] at h
              by_cases hibt : ib = true
              · simp only [hibt, ↓reduceIte, if_true, if_false] at h; (try simp at h); (try ok_inj h)
                exact ⟨(by first | exact h | exact h.2 | exact h.2.1), fun e => (by cases e), fun _ => ⟨hiaf, .inr (.inr ⟨hibt, (by first | exact h.1 | exact h | simp_all)⟩)⟩⟩
              · simp only [hibt, ↓reduceIte, if_true, if_false] at h; ok_inj h; first | exact h.elim | exact h.1.elim | simp_all
        · simp only [hiaf, ↓reduceIte, if_true, if_false] at h; ok_inj h; first | exact h.elim | exact h.1.elim | simp_all
      · simp only [↓reduceIte, if_true, if_false] at h
        by_cases hit : it = true
        · simp only [hit, ↓reduceIte, if_true, if_false] at h; (try simp at h); (try ok_inj h)
          exact ⟨(by first | exact h | exact h.2 | exact h.2.1), fun _ => .inl hit, fun e => by cases e⟩
        · simp only [hit, ↓reduceIte, if_true, if_false] at h
          by_cases hibt : ib = true
          · simp only [hibt, ↓reduceIte, if_true, if_false] at h; (try simp at h); (try ok_inj h)
            exact ⟨(by first | exact h | exact h.2 | exact h.2.1), fun _ => .inr ⟨hibt, (by first | exact h.1 | exact h | simp_all)⟩, fun e => by cases e⟩
          · simp only [hibt, ↓reduceIte, if_true, if_false] at h; ok_inj h; first | exact h.elim | exact h.1.elim | simp_all
    obtain ⟨e6, dtrue, dfalse⟩ := dec
    rw [← e6] at hg
    obtain ⟨e1, hhd⟩ := ts_hdrs hp h0
    rw [e1] at hk3
    have hlv : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ ⟨v⟩ := hl
    obtain ⟨g12, hk3v⟩ := imm_val hp hovT hk3
    obtain ⟨g23', htagv⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) htag
    have g23 : Grows ar2 ar3 := g23'
    obtain ⟨g34, hbxv⟩ := imm_val hp hovT hbx
    obtain ⟨g45, l1⟩ := ts_loop1 hp small hovT hlv h1
    obtain ⟨g56, l2⟩ := ts_loop2 hp hovT hlv h2
    have hgT : Grows ar6 T := by first | exact hg | (rw [e6]; exact hg) | (rw [← e6]; exact hg)
    have g36T : Grows ar3 T := (g34.trans (g45.trans g56)).trans hgT
    have tagv : ρ tag.val = ρ w.val &&& 3#64 := by
      rw [htagv T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) g36T.1
        (not_overflow_of_grows g36T hovT), hk3v (g23.trans g36T), ofNat_val_u64]
      have m3 : (abi.TAG_PRIMARY_MASK : U64).bv = 3#64 := by unfold abi.TAG_PRIMARY_MASK; rfl
      rw [m3]; rfl
    have bxv : ρ boxed.val = 2#64 := by
      rw [hbxv ((g45.trans g56).trans hgT), ofNat_val_u64]
      unfold abi.TAG_PRIMARY_BOXED; rfl
    have taglive : BeamcProofs.RouteB.Cut.Word.LiveSub E T tag →
        BeamcProofs.RouteB.Cut.Word.LiveSub E T w := alu_and_live hovT htag g36T
    obtain ⟨li1, li2⟩ := l1 (g56.trans hgT)
    obtain ⟨ls1, ls2⟩ := l2 hgT
    have hld : ∀ p ∈ hdrs.val, HdrNode ρ T w p ∧ ∃ lit, certcheck_mach.path_check.header_subtag_of ar lit w ep = ok (some p, ar) :=
      hhd (g12.trans ((g23.trans (g34.trans (g45.trans g56))).trans hgT))
    have hLL : BeamcProofs.RouteB.Cut.Word.LitsLive E T ⟨v⟩ →
        BeamcProofs.RouteB.Cut.Word.LitsLive E T ⟨v⟩ := id
    have ibs : ib = true → ρ w.val &&& 3#64 = 2#64 ∧
        (BeamcProofs.RouteB.Cut.Word.LitsLive E T ⟨v⟩ → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) := by
      intro e
      obtain ⟨heq, hlv'⟩ := says_eq_sound hp hgT hlv (hib.trans (by rw [e]))
      exact ⟨by rw [← tagv, heq, bxv], fun hL => taglive (hlv' (hLL hL)).1⟩
    have nbs : nb = true → ρ w.val &&& 3#64 ≠ 2#64 ∧
        (BeamcProofs.RouteB.Cut.Word.LitsLive E T ⟨v⟩ → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) := by
      intro e
      obtain ⟨hne, hlv'⟩ := says_ne_sound hp hgT hlv (hnb.trans (by rw [e]))
      exact ⟨by rw [← tagv, ← bxv]; exact hne, fun hL => taglive (hlv' (hLL hL)).1⟩
    refine ⟨imms, subs, ho, ?_, ?_, ?_, ?_⟩
    · rw [← e6]; exact g12.trans (g23.trans (g34.trans (g45.trans g56)))
    · intro hL
      cases holds
      · obtain ⟨hiaf, hrest⟩ := dfalse rfl
        by_cases him : imms.val = []
        · have hsub : subs.val ≠ [] := (type_shape_nonempty ho).resolve_left (by simpa using him)
          rcases hrest with e | e | ⟨e, -⟩
          · exact absurd e hsub
          · exact (nbs e).2 hL
          · exact (ibs e).2 hL
        · have h0l : 0 < imms.val.length := List.length_pos_iff.mpr him
          exact (li2 hiaf 0 h0l).2 (hLL hL)
      · rcases dtrue rfl with e | ⟨e, -⟩
        · obtain ⟨_, _, _, hlw⟩ := li1 e
          exact hlw (hLL hL)
        · exact (ibs e).2 hL
    · intro hh
      rcases dtrue hh with e | ⟨e, est⟩
      · obtain ⟨q, hq, hqe, -⟩ := li1 e
        exact .inl ⟨q, hq, hqe⟩
      · refine .inr ⟨(ibs e).1, ?_⟩
        obtain ⟨p, hp', s, hs, hps⟩ := ls1 est
        exact ⟨p, (hld p hp').1, (hld p hp').2, by simp only [↓reduceIte]; exact ⟨s, hs, hps⟩⟩
    · intro hh
      obtain ⟨hiaf, hrest⟩ := dfalse hh
      refine ⟨fun q hq => ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
        exact (li2 hiaf k hk).1
      · rcases hrest with e | e | ⟨e, esaf⟩
        · exact .inl e
        · exact .inr (.inl (nbs e).1)
        · obtain ⟨p, hp', hne⟩ := ls2 esaf
          exact .inr (.inr ⟨p, (hld p hp').1, (hld p hp').2, by simp only [Bool.false_eq_true, ↓reduceIte]; exact hne⟩)

/-- The view agrees with the current epoch's memory on every stable word (both generations). -/
def ViewAgreesAll (E : WEnv) : Prop :=
  ∃ m, E.memAt E.epoch = some m ∧ ∀ a x, E.view.stable a = some x → Memory.words m a = some x

theorem viewAgreesAll_of {E : WEnv} {lo top : Nat} (hy : E.ViewAgreesYoung lo top)
    (ho : E.ViewAgreesOld lo top) : ViewAgreesAll E := by
  obtain ⟨m1, hm1, hy⟩ := hy
  obtain ⟨m2, hm2, ho⟩ := ho
  rw [hm1] at hm2
  simp only [Option.some.injEq] at hm2
  subst hm2
  refine ⟨m1, hm1, fun a x hx => ?_⟩
  by_cases hr : lo ≤ a ∧ a + 8 ≤ top
  · exact hy a x hr.1 hr.2 hx
  · exact ho a x hr hx

/-- A header-subtag node of `w` whose header `Load` is of the current epoch. -/
def HdrCur (E : WEnv) (ρ : Nat → BitVec 64) (T : Arena) (w p : U32) : Prop :=
  ∃ x a1 e : U32, (wArena T)[x.val]? = some (.Load a1 e) ∧ e.val = E.epoch ∧
    ρ a1.val = ρ w.val - 2#64 ∧ ρ p.val = ρ x.val &&& 60#64

/-- **A header-subtag node's word**: with the current epoch's loads and the view agreeing with
memory, it is the stable header word at `w - 2`, masked by `60`. -/
theorem hdr_val (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E)
    {w hdr : U32} (hn : HdrCur E ρ T w hdr) {hd : UInt64}
    (hs : E.view.stable (ρ w.val - 2#64).toNat = some hd) :
    ρ hdr.val = BitVec.ofNat 64 hd.toNat &&& 60#64 := by
  obtain ⟨x, a1, e, hx, he, ha1, hh⟩ := hn
  obtain ⟨m, hm, hagr⟩ := hva
  have hm' : E.memAt (u e) = some m := by simp only [u]; rw [he]; exact hm
  have hl := hp.load _ _ _ _ hx hm'
  simp only [u] at hl
  have hw := hagr _ _ hs
  unfold Memory.words at hw
  split at hw
  · simp only [Option.some.injEq] at hw
    have hb : BitVec.ofNat 64 (ρ w.val - 2#64).toNat = ρ w.val - 2#64 :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [hh, hl, ha1, ← hw, hb]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · cases hw

/-- The `W_TYPE_SET` tail of `word_rule`, for any copy `L` of the literal-copy loop. -/
theorem ts_tail {L : certcheck_word.Lits → certcheck_word.Lits → Usize → Result certcheck_word.Lits}
    {pre : certcheck_word.Lits}
    (hL : ∀ all r, L pre all 0#usize = ok r → (∀ p ∈ all.v.val, p ∈ pre.v.val) →
      ∀ p ∈ r.v.val, p ∈ pre.v.val)
    {op : U16} {ar2 ar' : Arena} {wa lit ep : U32} {pol holds : Bool} {work2 work' : U64}
    (h : (if op ≥ ssa_sym.ssa.OP_TYPE_TEST then do
        let i ← ssa_sym.ssa.OP_TYPE_TEST + 100#u16
        if op < i then do
          let all ← certcheck_word.Lits.new
          let all1 ← L pre all 0#usize
          let all2 ← all1.push lit pol
          let i1 ← op - ssa_sym.ssa.OP_TYPE_TEST
          let (b2, ar3) ← certcheck_mach.path_check.type_set_rule ar2 all2 i1 wa holds ep
          ok (b2, ar3, work2)
        else ok (false, ar2, work2)
      else ok (false, ar2, work2) : Result (Bool × Arena × U64)) = ok (true, ar', work')) :
    ∃ all2 i1, (∀ p ∈ all2.v.val, p ∈ pre.v.val ∨ p = (lit, pol)) ∧ i1.val + 100 = op.val ∧
      i1.val < 100 ∧
      certcheck_mach.path_check.type_set_rule ar2 all2 i1 wa holds ep = ok (true, ar') := by
  have c100 : (ssa_sym.ssa.OP_TYPE_TEST : U16).val = 100 := by unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
  split at h
  swap
  · ok_inj h; exact h.1.elim
  rename_i hge
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have e200 : (ssa_sym.ssa.OP_TYPE_TEST + 100#u16 : Result U16) = ok 200#u16 := by
    unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
  rw [e200] at hi; ok_inj hi
  have hiv : i.val = 200 := by rw [← hi]; rfl
  split at h
  swap
  · ok_inj h; exact h.1.elim
  rename_i hlt
  obtain ⟨all, hall, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨all1, hall1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨all2, hall2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b1, ar3⟩, hts, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok (b1, ar3, work2) = ok (true, ar', work') at h
  ok_inj h
  obtain ⟨rfl, rfl, -⟩ := h
  have hge' : 100 ≤ op.val := by have := hge; simp only [ge_iff_le, UScalar.le_equiv, c100] at this; omega
  have hlt' : op.val < 200 := by have := hlt; simp only [UScalar.lt_equiv, hiv] at this; omega
  have hi1v : i1.val = op.val - 100 := by
    have hs := UScalar.sub_equiv op ssa_sym.ssa.OP_TYPE_TEST
    rw [hi1] at hs
    simp only [c100] at hs
    first | omega | (simp at hs; omega) | (obtain ⟨-, hs⟩ := hs; omega)
  refine ⟨all2, i1, ?_, by omega, by omega, hts⟩
  simp only [certcheck_word.Lits.new] at hall
  ok_inj hall
  have hsub := hL all all1 hall1 (by rw [← hall]; intro p hp; simp [alloc.vec.Vec.new] at hp)
  unfold certcheck_word.Lits.push at hall2
  obtain ⟨v, hv, hall2⟩ := (bind_eq_ok _ _ _).mp hall2
  ok_inj hall2
  rw [← hall2]
  intro p hp
  simp only at hp
  rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact .inl (hsub p hp)
  · simp at hp; exact .inr hp

end TypeSet

/-- **Rule 9, `W_TYPE_SET` on `is_binary` / `is_bitstring`** (type-test codes 8 / 9, which
`type_set_rule` hands to `binary_rule`: the boxed tag, the `REFC` / `HEAP` / `SUB` header subtags,
the sub-binary bit flag and the size's low 3 bits), named: an accepted rule grows the arena, `w`'s
subgraph is live when the literals' are, and the verdict is the type test's. -/
def BinaryRuleSound : Prop :=
  ∀ (T ar ar' : Arena) (E : WEnv) (ρ : Nat → BitVec 64) (l : certcheck_word.Lits) (code : U16)
    (w : U32) (holds : Bool) (ep : U32),
    (code = 8#u16 ∨ code = 9#u16) →
    certcheck_mach.path_check.type_set_rule ar l code w holds ep = ok (true, ar') →
    Grows ar' T → T.overflow = false → BeamcProofs.RouteB.Cut.Word.ArenaWF T →
    PathVal (wArena T) E ρ → E.epoch = ep.val →
    BeamcProofs.RouteB.Cut.Word.LitsTrue ρ l →
    Grows ar ar' ∧
    (BeamcProofs.RouteB.Cut.Word.LitsLive E T l → BeamcProofs.RouteB.Cut.Word.LiveSub E T w) ∧
    (ViewAgreesAll E → ∀ (v : FullVal) (b : Bool), FullRepr E.view (ρ w.val) v →
      BeamcProofs.SsaSym.typeTestVal code.val v = some b → b = holds)

end BeamcProofs.RouteB.Cut.Wexpand

namespace BeamcProofs.RouteB.Cut.Word
open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)
theorem codes27 :
    ((27#u16 = 1#u16) = False) ∧ ((27#u16 = 6#u16) = False) ∧ ((27#u16 = 11#u16) = False) ∧
    ((27#u16 = 18#u16) = False) ∧ ((27#u16 = 20#u16) = False) ∧ ((27#u16 = 23#u16) = False) ∧
    ((27#u16 = 26#u16) = False) ∧ ((27#u16 = 28#u16) = False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by decide)

/-! ## Past `word_rule`'s `value_leaves_kept` guards (from B3's `WordRule.lean` on
`feat/b3-assume-step`) -/

/-- One `value_leaves_kept` guard (`b1 ← kept; if b1 then X else reject`) on an accepted run: the
guard passed and `X` accepted. -/
theorem kept_leaf {α β : Type} {K : Result Bool} {X : Result (Bool × α × β)} {y : α × β} {z : α × β}
    (h : (do let b1 ← K; if b1 then X else ok (false, y)) = ok (true, z)) : X = ok (true, z) := by
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1
  · simp at h
  · simpa using h

/-- `word_rule`'s operand tail without its two `value_leaves_kept` guards (`b` present, then
absent). -/
theorem kept_strip {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2]
    [Decidable c3] {K : Result Bool} {X X' : Result (Bool × α × β)} {y z : α × β}
    (h : (if c1 then ok (false, y) else if c2 then (if c3 then ok (false, y) else
      (do let b1 ← K; if b1 then X else ok (false, y))) else
      (do let b1 ← K; if b1 then X' else ok (false, y))) = ok (true, z)) :
    (if c1 then ok (false, y) else if c2 then (if c3 then ok (false, y) else X) else X') =
      ok (true, z) := by
  by_cases e1 : c1
  · rw [if_pos e1] at h ⊢; exact h
  rw [if_neg e1] at h ⊢
  by_cases e2 : c2
  · rw [if_pos e2] at h ⊢
    by_cases e3 : c3
    · rw [if_pos e3] at h ⊢; exact h
    · rw [if_neg e3] at h ⊢; exact kept_leaf h
  · rw [if_neg e2] at h ⊢; exact kept_leaf h

/-- The same, `b` absent first (the shape `simp` leaves). -/
theorem kept_strip' {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2]
    [Decidable c3] {K : Result Bool} {X X' : Result (Bool × α × β)} {y z : α × β}
    (h : (if c1 then ok (false, y) else if c2 then
      (do let b1 ← K; if b1 then X' else ok (false, y)) else
      (if c3 then ok (false, y) else (do let b1 ← K; if b1 then X else ok (false, y)))) =
        ok (true, z)) :
    (if c1 then ok (false, y) else if c2 then X' else (if c3 then ok (false, y) else X)) =
      ok (true, z) := by
  by_cases e1 : c1
  · rw [if_pos e1] at h ⊢; exact h
  rw [if_neg e1] at h ⊢
  by_cases e2 : c2
  · rw [if_pos e2] at h ⊢; exact kept_leaf h
  · rw [if_neg e2] at h ⊢
    by_cases e3 : c3
    · rw [if_pos e3] at h ⊢; exact h
    · rw [if_neg e3] at h ⊢; exact kept_leaf h

/-- A guard whose both arms reject: the run rejects. -/
theorem kept_rej {α β : Type} {K : Result Bool} {y z : α × β}
    (h : (do let _ ← K; ok (false, y) : Result (Bool × α × β)) = ok (true, z)) : False := by
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  simp at h

/-- The operand tail when the rule body rejects outright (`simp` folded both arms of the guard):
the run rejects (stated as the rejecting equation, so callers continue as before). -/
theorem kept_none {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2]
    [Decidable c3] {K : Result Bool} {y z : α × β}
    (h : (if c1 then ok (false, y) else if c2 then
      (do let _ ← K; ok (false, y)) else
      (if c3 then ok (false, y) else (do let _ ← K; ok (false, y)))) =
        (ok (true, z) : Result (Bool × α × β))) :
    (ok (false, y) : Result (Bool × α × β)) = ok (true, z) := by
  by_cases e1 : c1
  · rw [if_pos e1] at h; exact h
  rw [if_neg e1] at h
  by_cases e2 : c2
  · rw [if_pos e2] at h; exact (kept_rej h).elim
  · rw [if_neg e2] at h
    by_cases e3 : c3
    · rw [if_pos e3] at h; exact h
    · rw [if_neg e3] at h; exact (kept_rej h).elim

/-- The same, `b` present first. -/
theorem kept_none' {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2]
    [Decidable c3] {K : Result Bool} {y z : α × β}
    (h : (if c1 then ok (false, y) else if c2 then
      (if c3 then ok (false, y) else (do let _ ← K; ok (false, y))) else
      (do let _ ← K; ok (false, y))) = (ok (true, z) : Result (Bool × α × β))) :
    (ok (false, y) : Result (Bool × α × β)) = ok (true, z) := by
  by_cases e1 : c1
  · rw [if_pos e1] at h; exact h
  rw [if_neg e1] at h
  by_cases e2 : c2
  · rw [if_pos e2] at h
    by_cases e3 : c3
    · rw [if_pos e3] at h; exact h
    · rw [if_neg e3] at h; exact (kept_rej h).elim
  · rw [if_neg e2] at h; exact (kept_rej h).elim

/-- One guard on an accepted run: the guard returned `true`. -/
theorem kept_leaf_true {α β : Type} {K : Result Bool} {X : Result (Bool × α × β)} {y : α × β} {z : α × β}
    (h : (do let b1 ← K; if b1 then X else ok (false, y)) = ok (true, z)) : K = ok true := by
  obtain ⟨b1, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1
  · simp at h
  · exact hk

/-- `kept_strip`'s shape on an accepted run: the guard (`value_leaves_kept`) returned `true`. -/
theorem kept_true {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2]
    [Decidable c3] {K : Result Bool} {X X' : Result (Bool × α × β)} {y z : α × β}
    (h : (if c1 then ok (false, y) else if c2 then (if c3 then ok (false, y) else
      (do let b1 ← K; if b1 then X else ok (false, y))) else
      (do let b1 ← K; if b1 then X' else ok (false, y))) = ok (true, z)) : K = ok true := by
  by_cases e1 : c1
  · rw [if_pos e1] at h; simp at h
  rw [if_neg e1] at h
  by_cases e2 : c2
  · rw [if_pos e2] at h
    by_cases e3 : c3
    · rw [if_pos e3] at h; simp at h
    · rw [if_neg e3] at h; exact kept_leaf_true h
  · rw [if_neg e2] at h; exact kept_leaf_true h

/-- `kept_strip'`'s shape on an accepted run: the guard returned `true`. -/
theorem kept_true' {α β : Type} {c1 c2 c3 : Prop} [Decidable c1] [Decidable c2]
    [Decidable c3] {K : Result Bool} {X X' : Result (Bool × α × β)} {y z : α × β}
    (h : (if c1 then ok (false, y) else if c2 then
      (do let b1 ← K; if b1 then X' else ok (false, y)) else
      (if c3 then ok (false, y) else (do let b1 ← K; if b1 then X else ok (false, y)))) =
        ok (true, z)) : K = ok true := by
  by_cases e1 : c1
  · rw [if_pos e1] at h; simp at h
  rw [if_neg e1] at h
  by_cases e2 : c2
  · rw [if_pos e2] at h; exact kept_leaf_true h
  · rw [if_neg e2] at h
    by_cases e3 : c3
    · rw [if_pos e3] at h; simp at h
    · rw [if_neg e3] at h; exact kept_leaf_true h

/-- Past `word_rule`'s `value_leaves_kept` guards on an accepted run (`h : … = ok (true, …)`). -/
syntax "kept_ok " ident ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max : tactic
macro_rules
  | `(tactic| kept_ok $h $_ar $_a $_b $_wa $_wb) => `(tactic| (
      first
      | replace $h:ident := kept_strip $h:ident
      | replace $h:ident := kept_strip' $h:ident
      | replace $h:ident := kept_none $h:ident
      | replace $h:ident := kept_none' $h:ident
      | (change (ite _ _ _) = _ at $h:ident
         first
         | replace $h:ident := kept_strip $h:ident
         | replace $h:ident := kept_strip' $h:ident)))

/-- The memory premise `W_TYPE_SET` reads under (named): the view agrees with the current
epoch's memory (`ViewAgreesYoung` / `ViewAgreesOld`, V2 / L1). That the header loads the rule
reads are of the current epoch is now the checker's own (`header_subtag_of` accepts only
`Load(_, ep)`, V1b), no longer a premise. -/
def TypeSetRun (T : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∃ lo top, E.ViewAgreesYoung lo top ∧ E.ViewAgreesOld lo top

/-- Sanity: `TypeSetRun` is met by every run whose view agrees. -/
theorem typeSetRun_of {T : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (hva : ∃ lo top, E.ViewAgreesYoung lo top ∧ E.ViewAgreesOld lo top) :
    TypeSetRun T E ρ := hva

/-- `RuleSound` for one run under a per-run premise `X ar' E ρ`, taken under the same binders and
run invariants as `RuleSound`: it constrains only the run at hand, never every arena / env. -/
def RuleSoundIf (Side : SideT) (r : Std.U16)
    (X : BeamcCore.Opt.ssa_sym.sym.Arena → WEnv → (Nat → BitVec 64) → Prop) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (pre : certcheck_word.Lits) (cond lit : Std.U32) (holds pol : Bool) (ep : Std.U32)
    (work : Std.U64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (work' : Std.U64)
    (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64),
    certcheck_mach.path_check.word_rule ar ps pre r cond holds lit pol ep work
      = ok (true, ar', work') →
    ar'.overflow = false →
    PathVal (wArena ar') E ρ →
    E.epoch = ep.val →
    ValSem f V ar' E →
    LitsTrue ρ pre →
    (∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsTrue ρ now) →
    LitTrue ρ lit.val pol →
    (E.valNode cond.val).isSome →
    LiveSub E ar' lit → LitsLive E ar' pre →
    (∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsLive E ar' now) →
    ArenaWF ar' →
    (∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
      Side f V E ρ ar' now (alloc.vec.Vec.deref alv) ep) →
    (∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      Side f V E ρ ar' pre (alloc.vec.Vec.deref alv) ep) →
    X ar' E ρ →
    CondIs E cond.val holds

theorem opRow_mid {o : Nat} (ho : 22 ≤ o) (va : FullVal) (x : Option FullVal) :
    BeamcProofs.SsaSym.opRow o va x = none := by
  unfold BeamcProofs.SsaSym.opRow
  split <;> first | omega | rfl

theorem evalOpX_tt {names : List String} {o : Nat} (h1 : 100 ≤ o) (h2 : o < 200) {va : FullVal}
    {x : Option FullVal} {v : FullVal} (h : BeamcProofs.SsaSym.evalOpX names o va x = some v) :
    x = none ∧ ∃ b, BeamcProofs.SsaSym.typeTestVal (o - 100) va = some b ∧ v = .bool b := by
  unfold BeamcProofs.SsaSym.evalOpX at h
  rw [opRow_mid (by omega)] at h
  dsimp only at h
  unfold BeamcProofs.SsaSym.extEval at h
  rw [if_pos ⟨h1, h2⟩] at h
  cases x with
  | some _ => simp at h
  | none =>
    refine ⟨rfl, ?_⟩
    simp only at h
    cases ht : BeamcProofs.SsaSym.typeTestVal (o - 100) va with
    | none => rw [ht] at h; cases h
    | some b => rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨b, rfl, h.symm⟩

set_option maxHeartbeats 3000000 in
/-- **`W_TYPE_SET`**: a type test `Op(OP_TYPE_TEST + c, a)` is the literals' tag / mask and
header-subtag verdict (`type_set_words`), by F-A's `typeShape_sound`. Given `WexpandSoundThm`
(`Wexpand.wexpandSoundThm`). -/
theorem rule_sound_W_TYPE_SET {Side : SideT} (hwx : BeamcProofs.RouteB.Cut.Word.WexpandSoundThm Side)
    (hbinS : Wexpand.BinaryRuleSound) :
    RuleSoundIf Side certcheck_word.W_TYPE_SET TypeSetRun := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl hawf hsP hsQ hrun
  have small := hawf.2
  obtain ⟨lo, top, hyo, hol⟩ := hrun
  have hview := Wexpand.viewAgreesAll_of hyo hol
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n11, n18, n20, n23, n26, n28⟩ := codes27
  rw [c27] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, n1, n6, n11, n18, n20, n23, n26, n28,
    W_LIT_SAME_eq, (eq_false (by decide) : ((27#u16 : Std.U16) = 29#u16) = False), ↓reduceIte] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hget := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  have hfr := Wexpand.wexpandFrameThm
  have c100 : (ssa_sym.ssa.OP_TYPE_TEST : Std.U16).val = 100 := by unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
  cases n with
  | Op op a b =>
    simp only at h
    obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨wa, ar1, work1⟩, hwa, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hvk : certcheck_word.value_leaves_kept ar2 a b wa wb = ok true := by
      first
      | exact kept_true h
      | exact kept_true' h
      | exact absurd (kept_none h) (by simp)
      | exact absurd (kept_none' h) (by simp)
      | (change (ite _ _ _) = _ at h
         first
         | exact kept_true h
         | exact kept_true' h)
    kept_ok h ar2 a b wa wb
    have hb2 := second_opnd hwb
    have g12 := second_grows hb2
    have p1 := hfr _ _ _ _ _ _ _ _ _ hwa
    have fin : wa ≠ ssa_sym.sym.NONE → ∀ all2 (i1 : Std.U16),
        (∀ p ∈ all2.v.val, p ∈ pre.v.val ∨ p = (lit, pol)) → i1.val + 100 = op.val → i1.val < 100 →
        certcheck_mach.path_check.type_set_rule ar2 all2 i1 wa holds ep = ok (true, ar') →
        CondIs E cond.val holds := by
      intro hwa0 all2 i1 hsub hi1 hi1l hts
      have hlt2 : LitsTrue ρ all2 := fun p hp => by
        rcases hsub p hp with hp | rfl
        · exact hpre p hp
        · exact hlit
      have hll2 : LitsLive E ar' all2 := fun p hp => by
        rcases hsub p hp with hp | rfl
        · exact hpl p hp
        · exact hll
      obtain ⟨g2, hlive, verd⟩ : Wexpand.Grows ar2 ar' ∧ (LitsLive E ar' all2 → LiveSub E ar' wa) ∧
          ∀ (va : FullVal) (bb : Bool), FullRepr E.view (ρ wa.val) va →
            BeamcProofs.SsaSym.typeTestVal i1.val va = some bb → bb = holds := by
        by_cases hb8 : i1 = 8#u16 ∨ i1 = 9#u16
        · obtain ⟨g2, hl2, hv2⟩ := hbinS ar' ar2 ar' E ρ all2 i1 wa holds ep hb8 hts
            (Wexpand.Grows.refl _) hov hawf hp hep hlt2
          exact ⟨g2, hl2, hv2 hview⟩
        obtain ⟨imms, subs, hshape, g2, hlive, htrue, hfalse⟩ :=
          Wexpand.type_set_words hp small hov hlt2 (not_or.mp hb8) hts (Wexpand.Grows.refl _)
        refine ⟨g2, hlive, fun va bb ra htt => ?_⟩
        have hiff := BeamcProofs.Sim.ReprRules.TypeShape.typeShape_sound hshape ra htt
        -- the header word read through the agreeing view
        have hdr_eq : ∀ hdr,
            (∃ lit, certcheck_mach.path_check.header_subtag_of ar2 lit wa ep = ok (some hdr, ar2)) → ∀ hd,
            E.view.stable (ρ wa.val - 2#64).toNat = some hd →
            ρ hdr.val = BitVec.ofNat 64 hd.toNat &&& 60#64 :=
          fun hdr ⟨l0, hf⟩ hd hs => by
            obtain ⟨-, x, a1, hx, ha1, hh⟩ := Wexpand.header_subtag_of_sound hp g2 hf
            exact Wexpand.hdr_val hp hview ⟨x, a1, ep, hx, hep.symm, ha1, hh⟩ hs
        have hcvt : ∀ (hd : UInt64) (s : Std.U64), (BitVec.ofNat 64 hd.toNat &&& 60#64 = s.bv ↔
            (hd &&& 60).toNat = s.val) := by
          intro hd s
          rw [BeamcProofs.Sim.ReprRules.TypeShape.u64_and60]
          constructor
          · intro e
            have := congrArg BitVec.toNat e
            simpa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd.toNat_lt] using this
          · intro e
            apply BitVec.eq_of_toNat_eq
            simpa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd.toNat_lt] using e
        cases holds
        · obtain ⟨hni, hns⟩ := hfalse rfl
          cases e : bb
          · rfl
          · exfalso
            rcases hiff.mp e with ⟨q, hq, hqe⟩ | ⟨h3, s, hs, hd, hst, hds⟩
            · exact hni q hq hqe
            · rcases hns with e0 | e0 | ⟨hdr, -, hn, hne⟩
              · rw [e0] at hs; cases hs
              · exact e0 h3
              · simp only [Bool.false_eq_true, ↓reduceIte] at hne
                exact hne s hs (by rw [hdr_eq hdr hn hd hst]; exact (hcvt hd s).mpr hds)
        · rcases htrue rfl with ⟨q, hq, hqe⟩ | ⟨h3, hdr, -, hn, hsays⟩
          · exact hiff.mpr (.inl ⟨q, hq, hqe⟩)
          · simp only [↓reduceIte] at hsays
            obtain ⟨s, hs, hse⟩ := hsays
            obtain ⟨hd, hst⟩ := BeamcProofs.Sim.ReprRules.TypeShape.fullRepr_boxed_header ra h3
            refine hiff.mpr (.inr ⟨h3, s, hs, hd, hst, ?_⟩)
            exact (hcvt hd s).mp (by rw [← hdr_eq hdr hn hd hst]; exact hse)
      have hget' := prefix_get (p1.1.trans (g12.1.trans g2.1)) hget
      have h14 : op.val ≠ 14 := by omega
      have hT := absArena_op hget' h14
      obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hv
      have hd := hden (by rintro ⟨o, a', b', e⟩; rw [hget'] at e; cases e)
      obtain ⟨va, hva, hcase⟩ := denote_op_some hT hd
      have hev : BeamcProofs.SsaSym.evalOpX V.names op.val va none = some v := by
        rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
        · exact he
        · exact absurd (evalOpX_tt (by omega) (by omega) he).1 (by simp)
      obtain ⟨-, bb, htt, rfl⟩ := evalOpX_tt (by omega) (by omega) hev
      obtain ⟨ins, out, hsig, hm⟩ := vs.typed cond.val op.val a.val b.val (.inl hT)
      have hsig' : BeamcProofs.SsaSym.opSig op.val = some ([some .Term], .Bool) := by
        unfold BeamcProofs.SsaSym.opSig; rw [if_pos ⟨by omega, by omega⟩]
      rw [hsig'] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      obtain ⟨fa, -⟩ := hm
      have la := lane_of vs fa hva
      have o2 := no_ovf_back g2.2 hov
      have o1 := no_ovf_back g12.2 o2
      have WX := hwx f V E ρ ar' now (alloc.vec.Vec.deref alv) ep hov hp hep vs (hlits now hnow) hawf (hsP alv halv now hnow)
      have hb0 : b.val = BeamcProofs.SsaSym.NONE := by
        rcases hcase with ⟨e, -⟩ | ⟨-, vb, -, he⟩
        · exact e
        · exact absurd (evalOpX_tt (by omega) (by omega) he).1 (by simp)
      have lv := vlkLive E ar' ar2 a b wa wb cond.val hvk g2.1 hawf
        (vkid_op hget (p1.1.trans g12.1)).1 (vkid_op hget (p1.1.trans g12.1)).2 (hlive hll2)
        (fun e => absurd (wb_none hb2 hb0) e)
      have ra := WX ar a work wa ar1 work1 hwa hwa0 (g12.1.trans g2.1) o1 lv.1 va hva
      rw [la] at ra
      simp only [LaneRepr] at ra
      have hcode : op.val - 100 = i1.val := by omega
      rw [hcode] at htt
      have hbb : bb = holds := verd va bb ra htt
      subst hbb
      simp only [BeamcProofs.SsaSym.valLane] at ht
      subst ht
      exact hv
    change (if _ then _ else _) = _ at h
    split at h
    · ok_inj h; exact h.1.elim
    rename_i hwa0
    split at h
    · split at h
      · ok_inj h; exact h.1.elim
      first
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop1_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop2_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop3_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop0_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
    · first
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop3_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop1_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop2_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
        | (obtain ⟨all2, i1, hsub, hi1, hi1l, hts⟩ := Wexpand.ts_tail (fun _ _ => Wexpand.word_rule_loop0_sub) h
           exact fin hwa0 all2 i1 hsub hi1 hi1l hts)
  | Fails op a b =>
    simp only at h
    obtain ⟨op1, hop1, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hop1; ok_inj hop1
    obtain ⟨alv, halv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨now, hnow, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨wa, ar1, work1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar2, work2, wb⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    kept_ok h ar2 a b wa wb
    -- `op | 0x8000` is no type-test code
    have hbig : 200 ≤ op1.val := by
      rw [← hop1, UScalar.val_or]
      have : (32768#u16).val = 32768 := rfl
      rw [this]
      have t1 : Nat.testBit (op.val ||| 32768) 15 = true := by
        rw [Nat.testBit_or]; exact Bool.or_eq_true_iff.mpr (.inr (by decide))
      exact le_trans (by decide) (Nat.ge_two_pow_of_testBit t1)
    have tail : ∀ (X : Result (Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64)),
        (if op1 ≥ ssa_sym.ssa.OP_TYPE_TEST then do
          let i ← ssa_sym.ssa.OP_TYPE_TEST + 100#u16
          if op1 < i then X else ok (false, ar2, work2)
        else ok (false, ar2, work2)) = ok (true, ar', work') → False := by
      intro X hx
      split at hx
      · obtain ⟨i, hi, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have e200 : (ssa_sym.ssa.OP_TYPE_TEST + 100#u16 : Result U16) = ok 200#u16 := by
          unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
        rw [e200] at hi; ok_inj hi
        have hiv : i.val = 200 := by rw [← hi]; rfl
        split at hx
        · rename_i hlt
          have := hlt; simp only [UScalar.lt_equiv, hiv] at this; omega
        · ok_inj hx; exact hx.1.elim
      · ok_inj hx; exact hx.1.elim
    change (if _ then _ else _) = _ at h
    split at h
    · ok_inj h; exact h.1.elim
    split at h
    · split at h
      · ok_inj h; exact h.1.elim
      · exact (tail _ h).elim
    · exact (tail _ h).elim
  | _ => simp at h

/-! ## Dispatch with the per-run premise (P3, #1663 chain) -/

/-- A rule sound for every run is sound under any per-run premise. -/
theorem RuleSound.toIf {Side : SideT} {r : Std.U16}
    {X : BeamcCore.Opt.ssa_sym.sym.Arena → WEnv → (Nat → BitVec 64) → Prop}
    (h : RuleSound Side r) : RuleSoundIf Side r X :=
  fun ar ps pre cond lit holds pol ep work ar' work' f V E ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 _ =>
    h ar ps pre cond lit holds pol ep work ar' work' f V E ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15

/-- **`word_rule_sound_of` under `TypeSetRun`**: every code's `RuleSoundIf … TypeSetRun`, from the
eight codes' `RuleSound` and `W_TYPE_SET`'s `RuleSoundIf` (`rule_sound_W_TYPE_SET`). `TypeSetRun`
(`ViewAgreesYoung` / `ViewAgreesOld` of the run's `WEnv`) is a named premise of the decision
obligation, discharged where the run's `WEnv` is built (V2 / L1), as for `RowSem IsLoadOp`. -/
theorem word_rule_sound_ofIf {Side : SideT}
    (s1 : RuleSound Side certcheck_word.W_TERM_ADD) (s6 : RuleSound Side certcheck_word.W_I64_CMP)
    (s11 : RuleSound Side certcheck_word.W_EXACT_EQ_IMM) (s18 : RuleSound Side certcheck_word.W_UNBOX)
    (s20 : RuleSound Side certcheck_word.W_TERM_ORDER) (s23 : RuleSound Side certcheck_word.W_I64_ARITH)
    (s26 : RuleSound Side certcheck_word.W_HDR_ARITY)
    (s27 : RuleSoundIf Side certcheck_word.W_TYPE_SET TypeSetRun)
    (s28 : RuleSound Side certcheck_word.W_TERM_CMP) (r : Std.U16) : RuleSoundIf Side r TypeSetRun := by
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  by_cases hr : r ∈ handled
  · simp only [handled, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← c1]; exact s1.toIf
    · rw [← c6]; exact s6.toIf
    · rw [← c11]; exact s11.toIf
    · rw [← c18]; exact s18.toIf
    · rw [← c20]; exact s20.toIf
    · rw [← c23]; exact s23.toIf
    · rw [← c26]; exact s26.toIf
    · rw [← c27]; exact s27
    · rw [← c28]; exact s28.toIf
    · rw [← W_LIT_SAME_eq]; exact rule_sound_W_LIT_SAME.toIf
  · intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h
    exact (word_rule_unhandled hr h).elim

end BeamcProofs.RouteB.Cut.Word
