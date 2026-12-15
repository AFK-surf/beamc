import BeamcProofs.RouteB.Checker.TypeSet

/-! # `hdr_arity_rule` (rule 9, `W_HDR_ARITY`, B3)

The header rules: `TEST_ARITY` (the header word, or the header shifted right by 6, against the
arity), `TYPE_TEST + 12` (`is_tuple`: a boxed word whose header subtag is 0) and
`IS_TAGGED_TUPLE` (the header and the first element). Every header / field read is a current-epoch
`Load` (`word_at`, V1b #1665), read through the agreeing view (`ViewAgreesYoung` / `Old`).
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

section HdrArity

variable {T : Arena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- `word_at` found a `Load` of the given epoch at `base_off = (w, off)`. -/
theorem word_at_load {ar : Arena} {x w ep : U32} {off : I64}
    (h : certcheck_mach.path_check.word_at ar x w off ep = ok true) :
    ∃ a1, ar.nodes.val[x.val]? = some (.Load a1 ep) ∧ certcheck_mach.base_off ar a1 = ok (w, off) := by
  unfold certcheck_mach.path_check.word_at at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg0 := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp at h; done)
  case Load a e =>
    dsimp only at h
    split at h
    · rename_i he
      subst he
      obtain ⟨p, hp', h⟩ := (bind_eq_ok _ _ _).mp h
      have := BeamcProofs.CertCheck.MemReadSem.pair_eq_true h
      subst this
      exact ⟨a, hg0, hp'⟩
    · simp at h

theorem hcast_i64_bv (c : U64) : (UScalar.hcast .I64 c).bv = c.bv := by
  apply BitVec.eq_of_toInt_eq
  have := hcast_i64_val' c
  simpa [IScalar.val] using this

set_option maxHeartbeats 2000000 in
/-- `base_off` with a non-zero offset: an `Add` / `Sub` of an immediate to the base. -/
theorem base_off_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T) {a w : U32}
    {off : I64} (h : certcheck_mach.base_off ar a = ok (w, off)) (hoff : off ≠ 0#i64) :
    ρ a.val = ρ w.val + off.bv ∧ ∃ k, ar.nodes.val[a.val]? = some (.Add w k) ∨
      ar.nodes.val[a.val]? = some (.Sub w k) := by
  unfold certcheck_mach.base_off at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (dsimp only at h; ok_inj h; exact absurd h.2.symm hoff)
  case Add b k =>
    dsimp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hgk := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
    cases n1 <;> try (dsimp only at h; ok_inj h; exact absurd h.2.symm hoff)
    case Imm c =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi; ok_inj hi; subst hi
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, k, .inl hgn⟩
      rw [hp.add _ _ _ (word_node hgn hg rfl)]
      simp only [u]
      rw [hp.imm _ _ (word_node hgk hg rfl), ofNat_val_u64, hcast_i64_bv]
  case Sub b k =>
    dsimp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hgk := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
    cases n1 <;> try (dsimp only at h; ok_inj h; exact absurd h.2.symm hoff)
    case Imm c =>
      dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi; ok_inj hi; subst hi
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [core.num.I64.wrapping_neg] at hi1; ok_inj hi1; subst hi1
      ok_inj h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, k, .inr hgn⟩
      rw [hp.sub _ _ _ (word_node hgn hg rfl)]
      simp only [u]
      rw [hp.imm _ _ (word_node hgk hg rfl), ofNat_val_u64, BitVec.sub_eq_add_neg]
      show _ = ρ b.val + -(UScalar.hcast .I64 c).bv
      rw [hcast_i64_bv]

/-- A current-epoch `Load` reads the agreeing view's stable word. -/
theorem load_view (hp : PathVal (wArena T) E ρ) (hva : ViewAgreesAll E) {x a1 e : U32}
    (hx : (wArena T)[x.val]? = some (.Load a1 e)) (he : e.val = E.epoch) {hd : UInt64}
    (hs : E.view.stable (ρ a1.val).toNat = some hd) : ρ x.val = BitVec.ofNat 64 hd.toNat := by
  obtain ⟨m, hm, hagr⟩ := hva
  have hm' : E.memAt (u e) = some m := by simp only [u]; rw [he]; exact hm
  have hl := hp.load _ _ _ _ hx hm'
  simp only [u] at hl
  have hw := hagr _ _ hs
  unfold Memory.words at hw
  split at hw
  · simp only [Option.some.injEq] at hw
    have hb : BitVec.ofNat 64 (ρ a1.val).toNat = ρ a1.val :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    rw [hl, ← hw, hb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · cases hw

/-- A tuple's word: the boxed pointer, its `hdrTuple` header and its elements. -/
theorem fullRepr_tuple_inv {h : HeapView} {w : BitVec 64} {es : List FullVal}
    (r : FullRepr h w (.tuple es)) :
    ∃ p, w = BitVec.ofNat 64 (p + 2) ∧ p % 8 = 0 ∧ p < 2 ^ 64 ∧ es.length < 2 ^ 58 ∧
      h.stable p = some (makeHeader hdrTuple es.length) ∧ FullReprElems h (p + 8) es := by
  cases r with
  | legacy _ hc => simp [isCell] at hc
  | tuple a b c d e => exact ⟨_, rfl, a, b, c, d, e⟩

theorem tuple_addr_m2 {p : Nat} (h8 : p % 8 = 0) (hp : p < 2 ^ 64) :
    BitVec.ofNat 64 (p + 2) - 2#64 = BitVec.ofNat 64 p ∧ (BitVec.ofNat 64 p).toNat = p := by
  have hp2 : p + 2 < 2 ^ 64 := by omega
  refine ⟨?_, by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]⟩
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp2]
  omega

theorem tuple_addr_6 {p : Nat} (h8 : p % 8 = 0) (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 (p + 2) + 6#64).toNat = p + 8 := by
  have hp2 : p + 8 < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem makeHeader_tuple_toNat {n : Nat} (hn : n < 2 ^ 58) : (makeHeader hdrTuple n).toNat = n * 64 := by
  unfold makeHeader hdrTuple
  simp [UInt64.toNat_ofNat]
  omega

end HdrArity

end BeamcProofs.RouteB.Cut.Wexpand
