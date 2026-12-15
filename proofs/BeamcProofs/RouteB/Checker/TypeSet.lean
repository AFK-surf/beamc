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
    ?_ ?_ _ _ ?_ h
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
      show k < j.val
      simp only [Slice.len, not_lt] at hj
      have := hj; simp at this; omega
  · refine ⟨Grows.refl _, fun _ => ⟨fun e => ?_, fun _ k _ hk => ?_⟩⟩
    · cases e
    · simp at hk

open BeamcCore.LowerRt in
theorem eq_some_true_u64 {a b : Option U64} {r : Bool}
    (h : BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.PartialEqU64 a b = ok r)
    (hr : r = true) : a = b := by
  subst hr
  cases a <;> cases b <;>
    simp_all [BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.PartialEqU64, read_discriminant, liftFun2] <;>
    first | decide | (revert h; decide) | skip

theorem opt_ne_false_u64 {o : Option U64} {x : U64}
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) o (some x) = ok false) :
    o = some x := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbt : b = true := by cases b <;> simp_all
  subst hbt
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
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
    {lit w p : U32}
    (h : certcheck_mach.path_check.header_subtag_of ar lit w = ok (some p, ar1)) :
    ar1 = ar ∧ HdrNode ρ T w p := by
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
      · simp only [hb2v, ↓reduceIte] at h; ok_inj h; exact h.1.elim
      simp only [hb2v, ↓reduceIte] at h
      have hb2f : b2 = false := by simpa using hb2v
      rw [hb2f] at hb2
      have hm60 := opt_ne_false_u64 hb2
      subst hm60
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hg2 := BeamcProofs.CertCheck.ArenaOk.get_ok hn2
      cases n2 <;> try (dsimp only at h; ok_inj h; exact h.1.elim)
      case Load a1 e =>
        try dsimp only at h
        obtain ⟨p1, hp1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · rename_i hb3t
          ok_inj h
          obtain ⟨rfl, rfl⟩ := h
          subst hb3t
          have hpq := BeamcProofs.CertCheck.MemReadSem.pair_eq_true hb3
          subst hpq
          refine ⟨rfl, x, a1, e, word_node hg2 hg rfl, base_off_m2 hp hg hp1, ?_⟩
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

set_option maxHeartbeats 2000000 in
/-- `header_subtag_of` does not change the arena. -/
theorem header_subtag_of_frame {ar ar1 : Arena} {lit w : U32} {o : Option U32}
    (h : certcheck_mach.path_check.header_subtag_of ar lit w = ok (o, ar1)) : ar1 = ar := by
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
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h <;> (ok_inj h; exact h.2.symm)

set_option maxHeartbeats 2000000 in
/-- **`type_set_rule`'s header loop**: the arena is unchanged, the literal vector is returned, and
every collected node is a header-subtag node of `w`. -/
theorem ts_loop0 (hp : PathVal (wArena T) E ρ) {ar ar' : Arena} (hg : Grows ar T)
    {l : certcheck_word.Lits} {w : U32} {v : alloc.vec.Vec (U32 × Bool)}
    {hdrs : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.type_set_rule_loop0 ar l w (alloc.vec.Vec.new U32) 0#usize
      = ok (ar', v, hdrs)) :
    ar' = ar ∧ v = l.v ∧ ∀ p ∈ hdrs.val, HdrNode ρ T w p := by
  unfold certcheck_mach.path_check.type_set_rule_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × alloc.vec.Vec U32 × Usize) => st.1 = ar ∧ ∀ p ∈ st.2.1.val, HdrNode ρ T w p)
    (fun (r : Arena × alloc.vec.Vec (U32 × Bool) × alloc.vec.Vec U32) =>
      r.1 = ar ∧ r.2.1 = l.v ∧ ∀ p ∈ r.2.2.val, HdrNode ρ T w p)
    ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, hd, i⟩ ⟨a2, hd2, i2⟩ ⟨rfl, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2', b⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨o, ar1⟩, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      have e1 := header_subtag_of_frame ho
      subst e1
      obtain ⟨⟨ar2, hdrs1⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      change ok (cont (ar2, hdrs1, i3)) = _ at step
      ok_inj step
      obtain ⟨rfl, rfl, -⟩ := step
      cases o with
      | none =>
        ok_inj hm; obtain ⟨rfl, rfl⟩ := hm
        exact ⟨rfl, inv⟩
      | some p =>
        obtain ⟨-, hnode⟩ := header_subtag_of_sound hp hg ho
        dsimp only at hm
        obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨v2, hv2, hm⟩ := (bind_eq_ok _ _ _).mp hm
        ok_inj hm; obtain ⟨rfl, rfl⟩ := hm
        refine ⟨rfl, fun q hq => ?_⟩
        split at hv2
        · ok_inj hv2; subst hv2; exact inv q hq
        · rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv2] at hq
          rcases List.mem_append.mp hq with hq | hq
          · exact inv q hq
          · simp at hq; subst hq; exact hnode
    · simp at step
  · rintro ⟨a1, hd, i⟩ y ⟨rfl, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact ⟨rfl, rfl, inv⟩
  · exact ⟨rfl, fun p hp => by simp [alloc.vec.Vec.new] at hp⟩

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
    (hh : certcheck_mach.path_check.type_set_rule_loop2_loop0 ar v subs hdrs st h true 0#usize
      = ok (ar', st', an')) :
    Grows ar ar' ∧ (Grows ar' T → (st' = true → st = true ∨ SubMatch ρ hdrs subs) ∧
      (an' = true → ∀ (hh : h.val < hdrs.val.length), ∀ s ∈ subs.val, ρ (hdrs.val[h.val]).val ≠ s.bv)) := by
  unfold certcheck_mach.path_check.type_set_rule_loop2_loop0 at hh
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
    unfold certcheck_mach.path_check.type_set_rule_loop2_loop0.body at step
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
    unfold certcheck_mach.path_check.type_set_rule_loop2_loop0.body at step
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
    (hh : certcheck_mach.path_check.type_set_rule_loop2 ar v subs hdrs false false 0#usize
      = ok (ar', st', saf')) :
    Grows ar ar' ∧ (Grows ar' T → (st' = true → SubMatch ρ hdrs subs) ∧
      (saf' = true → SubMiss ρ hdrs subs)) := by
  unfold certcheck_mach.path_check.type_set_rule_loop2 at hh
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Arena × Bool × Bool × Usize) => Grows ar x.1 ∧ (Grows x.1 T →
      (x.2.1 = true → SubMatch ρ hdrs subs) ∧ (x.2.2.1 = true → SubMiss ρ hdrs subs)))
    (fun (r : Arena × Bool × Bool) => Grows ar r.1 ∧ (Grows r.1 T →
      (r.2.1 = true → SubMatch ρ hdrs subs) ∧ (r.2.2 = true → SubMiss ρ hdrs subs)))
    ?_ ?_ _ _ ?_ hh
  · rintro ⟨a1, s1, f1, j⟩ ⟨a2, s2, f2, j2⟩ ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.type_set_rule_loop2.body at step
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
    unfold certcheck_mach.path_check.type_set_rule_loop2.body at step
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

end TypeSet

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

set_option maxHeartbeats 2000000 in
theorem rule_sound_W_TYPE_SET_probe (hwx : WexpandSoundThm) : RuleSound certcheck_word.W_TYPE_SET := by
  intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h hov hp hep vs hpre hlits hlit hsome hll hpl hsl
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  obtain ⟨n1, n6, n11, n18, n20, n23, n26, n28⟩ := codes27
  rw [c27] at h
  unfold certcheck_mach.path_check.word_rule at h
  simp only [c1, c6, c11, c18, c20, c23, c26, c27, c28, n1, n6, n11, n18, n20, n23, n26, n28,
    if_false, ite_false, ↓reduceIte] at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n with
  | Op op a b =>
    simp only at h
    trace_state
    sorry
  | Fails op a b =>
    simp only at h
    trace_state
    sorry
  | _ => simp at h
end BeamcProofs.RouteB.Cut.Word
